#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
GrantKompasBot - final integrated version with UI fixes, FSM-based search,
profile editing + immediate recommendations, safer JSON handling, and improved HTML.
"""
from __future__ import annotations

import asyncio
import json
import logging
import os
import re
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Dict, List, Optional, Set, Any
from urllib.parse import urljoin, urlparse

import aiohttp
from aiogram import Bot, types
from aiogram.utils import executor
from aiogram.types import (
    InlineKeyboardMarkup,
    InlineKeyboardButton,
    ReplyKeyboardRemove,
    ReplyKeyboardMarkup,
    KeyboardButton,
)
from aiogram.utils.exceptions import CantParseEntities, NetworkError, Unauthorized
from aiogram.dispatcher import Dispatcher, FSMContext
from aiogram.contrib.fsm_storage.memory import MemoryStorage
from aiogram.dispatcher.filters.state import State, StatesGroup
from apscheduler.schedulers.asyncio import AsyncIOScheduler
from bs4 import BeautifulSoup
from filelock import FileLock
from rapidfuzz import fuzz
from html import escape as html_escape

import ssl
ssl._create_default_https_context = ssl._create_unverified_context

PAGE_SIZE = 5
# Try to load .env if available
try:
    from dotenv import load_dotenv, find_dotenv

    env_path = os.getenv("ENV_PATH") or find_dotenv()
    if env_path:
        load_dotenv(env_path)
        print(f"🔐 .env loaded from: {env_path}")
except Exception:
    pass

# ---------------- CONFIG ----------------
TELEGRAM_TOKEN = (
    os.getenv("TELEGRAM_TOKEN")
)
if not TELEGRAM_TOKEN or ":" not in TELEGRAM_TOKEN:
    raise SystemExit("TELEGRAM_TOKEN not provided or invalid in environment")

DATA_DIR = Path(os.getenv("DATA_DIR", "data"))
DATA_DIR.mkdir(parents=True, exist_ok=True)

PROFILES_FILE = DATA_DIR / "profiles.json"
PROFILES_LOCK = str(PROFILES_FILE) + ".lock"

SCHEDULE_HOURS = int(os.getenv("SCHEDULE_HOURS", "24"))
TZ_OFFSET = int(os.getenv("TIMEZONE_OFFSET", "0"))
SCHED_TZ = timezone(timedelta(hours=TZ_OFFSET))

LOG_LEVEL = os.getenv("LOG_LEVEL", "INFO").upper()
logging.basicConfig(
    level=getattr(logging, LOG_LEVEL, logging.INFO),
    format="%(asctime)s | %(levelname)s | %(message)s",
    datefmt="%H:%M:%S",
)
logger = logging.getLogger(__name__)

_admins_raw = os.getenv("ADMIN_IDS", "")
ADMIN_IDS: List[int] = []
if _admins_raw:
    try:
        ADMIN_IDS = [int(x) for x in _admins_raw.split(",") if x.strip()]
    except Exception:
        logging.warning("Failed to parse ADMIN_IDS: %s", _admins_raw)
        ADMIN_IDS = []


def is_admin(user_id: int) -> bool:
    return bool(ADMIN_IDS) and (user_id in ADMIN_IDS)


ENABLE_EXPERTS = os.getenv("ENABLE_EXPERTS", "False").lower() in ("1", "true", "yes", "on")

# ---------------- BOT / GLOBALS ----------------
bot = Bot(token=TELEGRAM_TOKEN, parse_mode=None)
storage = MemoryStorage()
dp = Dispatcher(bot, storage=storage)
scheduler = AsyncIOScheduler(timezone=SCHED_TZ)

# global aiohttp session & connector
GLOBAL_CONNECTOR: Optional[aiohttp.TCPConnector] = None
GLOBAL_SESSION: Optional[aiohttp.ClientSession] = None

# In-memory state
_profiles: Dict[str, Dict[str, Any]] = {}  # chat_id -> profile dict (persisted to file)
user_question_state: Dict[int, Dict[str, Any]] = {}  # ephemeral questionnaire state (existing)
user_pages: Dict[int, Dict[str, Any]] = {}  # per-user pagination cache

# ---------------- FSM states ----------------
class SearchState(StatesGroup):
    waiting_query = State()


# Predefined lists (existing)
SHORT_REGIONS = [
    "Москва",
    "Московская область",
    "Санкт-Петербург",
    "Республика Татарстан",
    "Другой (ввести вручную)",
]
EXTENDED_REGIONS = SHORT_REGIONS + [
    "Краснодарский край",
    "Новосибирская область",
    "Республика Башкортостан",
    "Ростовская область",
    "Свердловская область",
]

SHORT_SECTORS = [
    "ИТ / Технологии",
    "Сельское хозяйство",
    "Производство",
    "Услуги / Торговля",
    "Другое (ввести вручную)",
]
EXTENDED_SECTORS = SHORT_SECTORS + [
    "Туризм",
    "Медицина / Биотех",
    "Образование",
    "Креативные индустрии",
]

# ---------------- Helpers: atomic write / load ----------------
def atomic_write_json(path: Path, data: Any):
    lock = FileLock(str(path) + ".lock")
    with lock:
        tmp = path.with_suffix(path.suffix + ".tmp")
        with tmp.open("w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=2)
            f.flush()
            os.fsync(f.fileno())
        tmp.replace(path)


def load_profiles():
    global _profiles
    lock = FileLock(PROFILES_LOCK)
    with lock:
        if PROFILES_FILE.exists():
            try:
                with PROFILES_FILE.open(encoding="utf-8") as fp:
                    _profiles = json.load(fp)
                    logger.info("Loaded %d profiles", len(_profiles))
            except Exception:
                logger.exception("Failed loading profiles; starting empty")
                _profiles = {}
        else:
            _profiles = {}


def save_profiles():
    try:
        atomic_write_json(PROFILES_FILE, _profiles)
        logger.info("Profiles saved (%d)", len(_profiles))
    except Exception:
        logger.exception("Failed to save profiles")


def get_profile(chat_id: int) -> Optional[Dict[str, Any]]:
    return _profiles.get(str(chat_id))


def set_profile(chat_id: int, region: str, sector: str):
    _profiles[str(chat_id)] = {
        "region": region,
        "sector": sector,
        "updated_at": datetime.utcnow().isoformat() + "Z",
    }
    save_profiles()


# ---------------- Text escaping for HTML messages ----------------
def safe_html(text: str) -> str:
    if text is None:
        return ""
    return html_escape(str(text), quote=True)


# ---------------- HTTP fetch with retries and 429 handling (existing) ----------------
async def fetch_html(session: aiohttp.ClientSession, url: str, retries: int = 3, timeout_total: int = 20) -> Optional[str]:
    headers = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)",
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "ru-RU,ru;q=0.9,en-US;q=0.8,en;q=0.7",
        "Referer": url,
    }
    for attempt in range(1, retries + 1):
        try:
            timeout = aiohttp.ClientTimeout(total=timeout_total)
            async with session.get(url, headers=headers, timeout=timeout, allow_redirects=True) as resp:
                if resp.status == 429:
                    ra = resp.headers.get("Retry-After")
                    try:
                        wait = int(ra)
                    except Exception:
                        wait = min(60, attempt * 5 + 5)
                    logger.warning("429 from %s; Retry-After=%s -> sleeping %s", url, ra, wait)
                    await asyncio.sleep(wait)
                    continue
                if 400 <= resp.status < 500:
                    logger.info("Client error %s for %s", resp.status, url)
                    return None
                resp.raise_for_status()
                return await resp.text()
        except aiohttp.ClientResponseError as e:
            logger.warning("HTTP error fetching %s (attempt %d/%d): %s", url, attempt, retries, e)
            if 400 <= getattr(e, "status", 500) < 500:
                break
        except aiohttp.ClientConnectorError as e:
            logger.warning("Connector error fetching %s (attempt %d/%d): %s", url, attempt, retries, e)
        except Exception as e:
            logger.exception("Unexpected error fetching %s (attempt %d/%d): %s", url, attempt, retries, e)
        await asyncio.sleep(min(30, 1 + attempt * 2))
    return None


# ---------------- Parsers (existing) ----------------
def normalize_url(href: str, base: str) -> str:
    if not href:
        return ""
    href = href.strip()
    if href.startswith("//"):
        return "https:" + href
    if href.startswith("http://") or href.startswith("https://"):
        return href
    try:
        return urljoin(base, href)
    except Exception:
        return base + href


def extract_first_href(tag) -> str:
    if not tag:
        return ""
    try:
        if getattr(tag, "name", None) == "a" and tag.get("href"):
            return tag.get("href")
        a = tag.find("a", href=True)
        if a and a.get("href"):
            return a.get("href")
        parent_a = tag.find_parent("a", href=True)
        if parent_a and parent_a.get("href"):
            return parent_a.get("href")
        for sib in list(tag.next_siblings) + list(tag.previous_siblings):
            if getattr(sib, "name", None) == "a" and sib.get("href"):
                return sib.get("href")
    except Exception:
        pass
    return ""


async def parse_nmp(session: aiohttp.ClientSession) -> List[Dict[str, str]]:
    url = "https://gisp.gov.ru/nmp/"
    results: List[Dict[str, str]] = []
    html = await fetch_html(session, url)
    if not html:
        logger.info("[NMP] no HTML")
        return results
    soup = BeautifulSoup(html, "html.parser")
    for a in soup.find_all("a", href=True):
        text = a.get_text(strip=True)
        if not text:
            continue
        if any(w in text.lower() for w in ["мер", "поддерж", "грант", "субсид"]):
            href = normalize_url(a.get("href", ""), url)
            results.append({"title": text, "url": href, "source": "ГИСП"})
    if not results:
        for tag in soup.find_all(["h2", "h3", "p", "li"]):
            text = tag.get_text(strip=True)
            if not text:
                continue
            if any(w in text.lower() for w in ["мер", "поддерж", "грант", "субсид"]):
                href = extract_first_href(tag)
                href = normalize_url(href, url) if href else ""
                results.append({"title": text, "url": href, "source": "ГИСП"})
    path = DATA_DIR / f"nmp_{datetime.now():%Y%m%d}.json"
    try:
        atomic_write_json(path, results)
        logger.info("✅ [NMP] saved %d → %s", len(results), path.name)
    except Exception:
        logger.exception("Failed to write NMP file")
    return results


async def parse_promote(session: aiohttp.ClientSession) -> List[Dict[str, str]]:
    url = "https://promote.budget.gov.ru/measures"
    results: List[Dict[str, str]] = []
    html = await fetch_html(session, url)
    if not html:
        logger.info("[Promote] no HTML")
        return results
    soup = BeautifulSoup(html, "html.parser")
    for tag in soup.find_all(["a", "li", "article"]):
        text = tag.get_text(strip=True)
        if not text:
            continue
        if any(w in text.lower() for w in ["мер", "поддерж", "грант", "субсид", "финанс"]):
            href = extract_first_href(tag)
            href = normalize_url(href, url) if href else ""
            results.append({"title": text, "url": href, "source": "Promote"})
    path = DATA_DIR / f"promote_{datetime.now():%Y%m%d}.json"
    try:
        atomic_write_json(path, results)
        logger.info("✅ [Promote] saved %d → %s", len(results), path.name)
    except Exception:
        logger.exception("Failed to write Promote file")
    return results


async def parse_msp(session: aiohttp.ClientSession) -> List[Dict[str, str]]:
    candidates = [
        "https://мсп.рф/support-measures/",
        "https://мсп.рф/",
        "https://msp.gov.ru/",
        "https://msp.ru/",
    ]
    results: List[Dict[str, str]] = []
    for url in candidates:
        html = await fetch_html(session, url)
        if not html:
            logger.info("[MSP] no HTML from %s", url)
            continue
        soup = BeautifulSoup(html, "html.parser")
        for tag in soup.find_all(["a", "h2", "h3", "li", "p"]):
            text = tag.get_text(strip=True)
            if not text:
                continue
            if any(w in text.lower() for w in ["поддерж", "грант", "финанс", "субсид", "мер"]):
                href = extract_first_href(tag)
                href = normalize_url(href, url) if href else ""
                results.append({"title": text, "url": href, "source": "МСП.РФ"})
        if results:
            logger.info("[MSP] got %d results from %s", len(results), url)
            break
    path = DATA_DIR / f"msp_{datetime.now():%Y%m%d}.json"
    try:
        atomic_write_json(path, results)
        logger.info("✅ [MSP] saved %d → %s", len(results), path.name)
    except Exception:
        logger.exception("Failed to write MSP file")
    return results


# ---------------- Update & merge (existing) ----------------
MERGED_PREFIX = "supports_all_"


async def update_supports_data() -> List[Dict[str, str]]:
    logger.info("🔄 Updating supports data...")
    global GLOBAL_SESSION
    if GLOBAL_SESSION is None:
        logger.warning("No HTTP session; skipping update")
        return []
    all_measures: List[Dict[str, str]] = []
    for func in (parse_nmp, parse_msp, parse_promote):
        try:
            res = await func(GLOBAL_SESSION)
            if isinstance(res, list):
                all_measures.extend(res)
        except Exception:
            logger.exception("Error running %s", func.__name__)
    # dedupe by URL or title
    unique: List[Dict[str, str]] = []
    seen: Set[str] = set()
    for m in all_measures:
        key = (m.get("url") or m.get("title") or "").strip()
        if not key:
            continue
        if key in seen:
            continue
        seen.add(key)
        unique.append(m)
    merged_path = DATA_DIR / f"{MERGED_PREFIX}{datetime.now():%Y%m%d}.json"
    if unique:
        try:
            atomic_write_json(merged_path, unique)
            logger.info("✅ Merged saved %d entries → %s", len(unique), merged_path.name)
        except Exception:
            logger.exception("Failed to write merged file")
    else:
        logger.info("No new entries; merged not written")
    return unique


# ---------------- Pagination & UI (HTML links) ----------------
def chunk_data(data: List[Any], size: int = 5):
    for i in range(0, len(data), size):
        yield data[i : i + size]


async def send_supports_page_html(chat_id: int, pages: List[List[Dict]], page: int, title: str = "Меры поддержки"):
    if page < 0 or page >= len(pages):
        await safe_send(chat_id, "Неверная страница.")
        return

    data = pages[page]
    parts = []
    for i, m in enumerate(data, start=page * PAGE_SIZE + 1):
        t = safe_html(m.get("title", "Без названия"))
        src = safe_html(m.get("source", ""))
        url = m.get("url", "")
        line = f"<b>{i}.</b> <b>{t}</b>"
        if url:
            line += f"\n   <a href=\"{html_escape(url, quote=True)}\">Перейти</a>"
        if src:
            line += f"\n   Источник: {src}"
        parts.append(line)

    kb = InlineKeyboardMarkup(row_width=2)
    
    # Определяем префикс для пагинации в зависимости от типа
    current_type = user_pages.get(chat_id, {}).get("type", "")
    prefix = "pagegen_" if current_type != "all" else "pageall_"
    
    if page > 0:
        kb.insert(InlineKeyboardButton("Назад", callback_data=f"{prefix}{page-1}"))
    if page < len(pages) - 1:
        kb.insert(InlineKeyboardButton("Вперёд", callback_data=f"{prefix}{page+1}"))
    kb.add(InlineKeyboardButton("Обновить базу", callback_data="supports_update"))

    header = f"<b>{title}</b> ({page + 1}/{len(pages)})"
    body = header + ("\n\n" + "\n\n".join(parts) if parts else "\n\nНет записей.")

    await safe_send(chat_id, body, parse_mode="HTML", reply_markup=kb, disable_web_page_preview=True)


@dp.callback_query_handler(lambda c: c.data and c.data.startswith("page_"))
async def paginate_supports(callback: types.CallbackQuery):
    try:
        page = int(callback.data.split("_", 1)[1])
    except Exception:
        await callback.answer("Неверная страница.")
        return
    state = user_pages.get(callback.message.chat.id)
    if not state:
        await callback.answer("Нет данных для отображения.")
        return
    try:
        await callback.message.delete()
    except Exception:
        pass
    await send_supports_page_html(callback.message.chat.id, state["pages"], page)
    state["page"] = page
    await callback.answer()


# ---------------- Questionnaire (Inline) ----------------
def build_region_kb(mode: str = "short") -> InlineKeyboardMarkup:
    kb = InlineKeyboardMarkup(row_width=2)
    items = SHORT_REGIONS if mode == "short" else EXTENDED_REGIONS
    for r in items:
        if "Друг" in r:
            kb.insert(InlineKeyboardButton(r, callback_data="reg:manual"))
        else:
            kb.insert(InlineKeyboardButton(r, callback_data=f"reg:{r}"))
    if mode == "short":
        kb.add(InlineKeyboardButton("Ещё регионы", callback_data="reg:more"))
    kb.add(InlineKeyboardButton("Отмена", callback_data="reg:cancel"))
    return kb


def build_sector_kb(mode: str = "short") -> InlineKeyboardMarkup:
    kb = InlineKeyboardMarkup(row_width=2)
    items = SHORT_SECTORS if mode == "short" else EXTENDED_SECTORS
    for s in items:
        if "Другое" in s or "Другой" in s:
            kb.insert(InlineKeyboardButton(s, callback_data="sec:manual"))
        else:
            kb.insert(InlineKeyboardButton(s, callback_data=f"sec:{s}"))
    if mode == "short":
        kb.add(InlineKeyboardButton("Ещё сферы", callback_data="sec:more"))
    kb.add(InlineKeyboardButton("Отмена", callback_data="sec:cancel"))
    return kb


async def start_questionnaire_inline(chat_id: int, mode: str = "short"):
    user_question_state[chat_id] = {"step": "region_select", "mode": mode, "data": {}}
    await safe_send(chat_id, "Выбери регион из списка (или нажми «Другой» чтобы ввести вручную):", reply_markup=build_region_kb(mode))


@dp.callback_query_handler(lambda c: c.data and c.data.startswith("reg:"))
async def handle_region_callback(callback: types.CallbackQuery):
    data = callback.data.split(":", 1)[1]
    chat_id = callback.message.chat.id
    if data == "more":
        user_question_state[chat_id] = {"step": "region_select", "mode": "extended", "data": {}}
        try:
            await callback.message.edit_text("Выбери регион (расширенный список):", reply_markup=build_region_kb("extended"))
        except Exception:
            await safe_send(chat_id, "Выбери регион (расширенный список):", reply_markup=build_region_kb("extended"))
        await callback.answer()
        return
    if data == "manual":
        user_question_state[chat_id] = {"step": "region_manual", "mode": user_question_state.get(chat_id, {}).get("mode", "short"), "data": {}}
        try:
            await callback.message.edit_text("Введи, пожалуйста, название региона вручную (например: Калининградская область).", reply_markup=None)
        except Exception:
            await safe_send(chat_id, "Введи, пожалуйста, название региона вручную (например: Калининградская область).")
        await callback.answer()
        return
    if data == "cancel":
        user_question_state.pop(chat_id, None)
        try:
            await callback.message.edit_text("Заполнение анкеты отменено.", reply_markup=None)
        except Exception:
            await safe_send(chat_id, "Заполнение анкеты отменено.")
        await callback.answer()
        return
    # chosen region
    region = data
    state = user_question_state.get(chat_id, {"mode": "short", "data": {}})
    state["data"]["region"] = region
    state["step"] = "sector_select"
    user_question_state[chat_id] = state
    try:
        await callback.message.edit_text(f"Регион выбран: {region}\n\nТеперь выбери сферу деятельности:", reply_markup=build_sector_kb(state.get("mode", "short")))
    except Exception:
        await safe_send(chat_id, f"Регион выбран: {region}\n\nТеперь выбери сферу деятельности:", reply_markup=build_sector_kb(state.get("mode", "short")))
    await callback.answer()


@dp.callback_query_handler(lambda c: c.data and c.data.startswith("sec:"))
async def handle_sector_callback(callback: types.CallbackQuery):
    data = callback.data.split(":", 1)[1]
    chat_id = callback.message.chat.id
    if data == "more":
        state = user_question_state.get(chat_id, {"mode": "short", "data": {}})
        state["mode"] = "extended"
        user_question_state[chat_id] = state
        try:
            await callback.message.edit_text("Выбери сферу (расширенный список):", reply_markup=build_sector_kb("extended"))
        except Exception:
            await safe_send(chat_id, "Выбери сферу (расширенный список):", reply_markup=build_sector_kb("extended"))
        await callback.answer()
        return
    if data == "manual":
        state = user_question_state.get(chat_id, {"mode": "short", "data": {}})
        state["step"] = "sector_manual"
        user_question_state[chat_id] = state
        try:
            await callback.message.edit_text("Введи, пожалуйста, сферу деятельности вручную (коротко):", reply_markup=None)
        except Exception:
            await safe_send(chat_id, "Введи, пожалуйста, сферу деятельности вручную (коротко):")
        await callback.answer()
        return
    if data == "cancel":
        user_question_state.pop(chat_id, None)
        try:
            await callback.message.edit_text("Заполнение анкеты отменено.", reply_markup=None)
        except Exception:
            await safe_send(chat_id, "Заполнение анкеты отменено.")
        await callback.answer()
        return
    sector = data
    state = user_question_state.get(chat_id, {})
    region = state.get("data", {}).get("region", "")
    # save profile here (and then send tailored results)
    set_profile(chat_id, region, sector)
    user_question_state.pop(chat_id, None)
    try:
        await callback.message.edit_text(f"Готово! Профиль сохранён:\nРегион: {safe_html(region)}\nСфера: {safe_html(sector)}", reply_markup=None)
    except Exception:
        await safe_send(chat_id, f"Готово! Профиль сохранён:\nРегион: {region}\nСфера: {sector}")
    # Immediately send tailored measures for the user
    try:
        await send_supports_by_profile(chat_id)
    except Exception:
        logger.exception("Failed sending supports by profile after profile save")
    await callback.answer()


@dp.message_handler(lambda message: user_question_state.get(message.chat.id, {}).get("step") == "region_manual")
async def handle_region_manual(message: types.Message):
    chat_id = message.chat.id
    text = (message.text or "").strip()
    if not text:
        await safe_send(chat_id, "Пожалуйста, введи название региона текстом.")
        return
    state = user_question_state.get(chat_id, {})
    state["data"]["region"] = text
    state["step"] = "sector_select"
    user_question_state[chat_id] = state
    try:
        await safe_send(chat_id, f"Регион сохранён как: {safe_html(text)}\n\nТеперь выбери сферу деятельности:", reply_markup=build_sector_kb(state.get("mode", "short")))
    except Exception:
        await safe_send(chat_id, f"Регион сохранён как: {text}\n\nТеперь выбери сферу деятельности:")


@dp.message_handler(lambda message: user_question_state.get(message.chat.id, {}).get("step") == "sector_manual")
async def handle_sector_manual(message: types.Message):
    chat_id = message.chat.id
    text = (message.text or "").strip()
    if not text:
        await safe_send(chat_id, "Пожалуйста, введи сферу деятельности текстом.")
        return
    state = user_question_state.get(chat_id, {})
    region = state.get("data", {}).get("region", "")
    set_profile(chat_id, region, text)
    user_question_state.pop(chat_id, None)
    try:
        await safe_send(chat_id, f"Готово! Профиль сохранён:\nРегион: {safe_html(region)}\nСфера: {safe_html(text)}", reply_markup=ReplyKeyboardRemove())
    except Exception:
        await safe_send(chat_id, f"Готово! Профиль сохранён:\nРегион: {region}\nСфера: {text}")
    # send tailored measures
    try:
        await send_supports_by_profile(chat_id)
    except Exception:
        logger.exception("Failed sending supports by profile after manual sector save")


# ---------------- New: send supports by profile ----------------
async def send_supports_by_profile(chat_id: int):
    profile = get_profile(chat_id)
    if not profile:
        await safe_send(chat_id, "⚠️ Профиль не найден. Заполните профиль через /profile или /start.")
        return

    # Load most recent merged file safely
    merged_files = sorted([f for f in os.listdir(DATA_DIR) if f.startswith(MERGED_PREFIX) and f.endswith(".json")], reverse=True)
    if not merged_files:
        await safe_send(chat_id, "⚠️ Пока нет данных о мерах. Нажмите «Обновить» чтобы загрузить.")
        return
    path = DATA_DIR / merged_files[0]
    try:
        # avoid reading while being written by using try/except
        with path.open(encoding="utf-8") as f:
            try:
                data = json.load(f)
            except json.JSONDecodeError:
                logger.warning("Broken JSON file skipped: %s", path.name)
                await safe_send(chat_id, "⚠️ Данные обновляются, попробуйте через несколько секунд.")
                return
    except Exception:
        logger.exception("Failed reading merged file")
        await safe_send(chat_id, "⚠️ Ошибка чтения данных мер.")
        return

    region = (profile.get("region") or "").lower()
    sector = (profile.get("sector") or "").lower()

    matches: List[Dict[str, str]] = []
    for item in data:
        text = f"{item.get('title','')} {item.get('source','')} {item.get('url','')}".lower()
        # simple matching logic: either region or sector appears in text
        if (region and region in text) or (sector and sector in text):
            matches.append(item)
    # if nothing matched, relax to fuzzy matching by sector
    if not matches and sector:
        for item in data:
            title = (item.get("title") or "").lower()
            score = 0
            try:
                score = fuzz.token_set_ratio(sector, title)
            except Exception:
                score = 0
            if score >= 65:
                matches.append(item)

    if not matches:
        await safe_send(chat_id, "😔 К сожалению, подходящих мер по вашему профилю не найдено.")
        return

    await safe_send(chat_id, "🎯 <b>Подходящие меры поддержки по вашему профилю:</b>", parse_mode="HTML")
    for item in matches[:7]:
        title = safe_html(item.get("title", "Без названия"))
        source = safe_html(item.get("source", "Источник"))
        url = item.get("url", "")
        msg = f"<b>🔹 {title}</b>"
        if url:
            msg += f"\n🔗 <a href=\"{html_escape(url, quote=True)}\">Перейти</a>"
        await safe_send(chat_id, msg, parse_mode="HTML", disable_web_page_preview=True)


# ---------------- Commands: /start /profile (modified to include bottom keyboard) ----------------

# bottom reply keyboard
MAIN_REPLY_KB = ReplyKeyboardMarkup(resize_keyboard=True)
MAIN_REPLY_KB.add(KeyboardButton("👤 Профиль"))
MAIN_REPLY_KB.add(KeyboardButton("📦 Меры поддержки"))
MAIN_REPLY_KB.add(KeyboardButton("🔍 Поиск"))



@dp.message_handler(commands=["start"])
async def start_cmd(message: types.Message):
    logger.info("/start from %s", message.from_user.id)
    profile = get_profile(message.chat.id)
    kb_main = InlineKeyboardMarkup()
    kb_main.add(InlineKeyboardButton("📋 Меры поддержки", callback_data="supports"))
    kb_main.add(InlineKeyboardButton("🔍 Поиск", callback_data="start_search"))

    if profile:
        text = (
            "👋 Привет! Я GrantKompasBot — помогу найти меры поддержки.\n\n"
            f"Твой профиль: регион — {safe_html(profile.get('region','?'))}, сфера — {safe_html(profile.get('sector','?'))}\n\n"
            "Выбери действие ниже 👇"
        )
        await safe_send(message.chat.id, text, reply_markup=kb_main, parse_mode="HTML")
    else:
        kb = InlineKeyboardMarkup()
        kb.add(InlineKeyboardButton("Заполнить анкету (короткий список)", callback_data="q:short"))
        kb.add(InlineKeyboardButton("Заполнить анкету (расширенный список)", callback_data="q:extended"))
        kb.add(InlineKeyboardButton("Заполнить позже", callback_data="q:later"))
        await safe_send(message.chat.id, "👋 Привет! Чтобы подбирать меры под тебя, хочешь заполнить короткую анкету сейчас?", reply_markup=kb)

    # and always send reply keyboard
    try:
        await bot.send_message(message.chat.id, "Меню:", reply_markup=MAIN_REPLY_KB)
    except Exception:
        pass


@dp.callback_query_handler(lambda c: c.data and c.data.startswith("q:"))
async def handle_q_start(callback: types.CallbackQuery):
    mode = callback.data.split(":", 1)[1]
    chat_id = callback.message.chat.id
    if mode == "later":
        await callback.answer("Хорошо — можешь заполнить анкету позже через /profile")
        try:
            await callback.message.edit_text("Окей — заполнишь позже. Используй /profile, чтобы заполнить.", reply_markup=None)
        except Exception:
            pass
        return
    if mode in ("short", "extended"):
        await callback.answer()
        await start_questionnaire_inline(chat_id, mode)
        return
    await callback.answer()


@dp.message_handler(commands=["profile"])
async def profile_cmd(message: types.Message):
    profile = get_profile(message.chat.id)
    if not profile:
        kb = InlineKeyboardMarkup()
        kb.add(InlineKeyboardButton("Заполнить анкету (короткий список)", callback_data="q:short"))
        kb.add(InlineKeyboardButton("Заполнить анкету (расширенный список)", callback_data="q:extended"))
        await safe_send(message.chat.id, "Профиль не заполнен. Заполнить анкету сейчас?", reply_markup=kb)
        return
    kb = InlineKeyboardMarkup()
    kb.add(InlineKeyboardButton("Изменить профиль (короткий список)", callback_data="q:short"))
    kb.add(InlineKeyboardButton("Изменить профиль (расширенный список)", callback_data="q:extended"))
    await safe_send(
        message.chat.id,
        f"Твой профиль:\nРегион: {safe_html(profile.get('region'))}\nСфера: {safe_html(profile.get('sector'))}\n\nЕсли хочешь изменить — выбери опцию:",
        reply_markup=kb,
        parse_mode="HTML",
    )


# ---------------- New handlers: bottom keyboard buttons ----------------

@dp.message_handler(lambda m: m.text == "👤 Профиль", state = "*")
async def bottom_profile(m: types.Message, state: FSMContext):
    await state.finish()
    profile = get_profile(m.chat.id)
    if not profile:
        kb = InlineKeyboardMarkup().add(InlineKeyboardButton("✏️ Редактировать профиль", callback_data="q:short"))
        await safe_send(m.chat.id, "Профиль не заполнен.", reply_markup=kb)
        return
    text = (
        f"👤 <b>Профиль</b>\n\n"
        f"ID: <code>{m.from_user.id}</code>\n"
        f"Имя: {safe_html(m.from_user.full_name)}\n"
        f"Регион: {safe_html(profile.get('region','—'))}\n"
        f"Сфера: {safe_html(profile.get('sector','—'))}"
    )
    kb = InlineKeyboardMarkup().add(InlineKeyboardButton("✏️ Редактировать профиль", callback_data="q:short"))
    await safe_send(m.chat.id, text, parse_mode="HTML", reply_markup=kb)


@dp.message_handler(lambda m: m.text == "📦 Меры поддержки", state = "*")
async def bottom_supports_menu(m: types.Message, state: FSMContext):
    await state.finish()
    kb = InlineKeyboardMarkup(row_width=1)
    kb.add(InlineKeyboardButton("🔸 По моему профилю", callback_data="supports_by_profile"))
    kb.add(InlineKeyboardButton("📋 Все меры (общий список)", callback_data="supports_all"))
    kb.add(InlineKeyboardButton("🔧 Ручной фильтр/Поиск", callback_data="supports_manual"))
    kb.add(InlineKeyboardButton("🔄 Обновить базу", callback_data="supports_update"))
    await safe_send(m.chat.id, "Выберите вариант отображения мер:", reply_markup=kb)


@dp.message_handler(lambda m: m.text == "🔍 Поиск", state = "*")
async def bottom_search(m: types.Message, state: FSMContext):
    await state.finish()
    # set FSM to wait for query
    await SearchState.waiting_query.set()
    await safe_send(m.chat.id, "🔎 Введите текст для поиска мер поддержки (например: грант ИТ):", reply_markup=MAIN_REPLY_KB)


@dp.callback_query_handler(lambda c: c.data == "start_search")
async def cb_start_search(c: types.CallbackQuery):
    await c.answer()
    await SearchState.waiting_query.set()
    try:
        await c.message.answer("🔎 Введите текст для поиска мер поддержки:", reply_markup=MAIN_REPLY_KB)
    except Exception:
        pass


@dp.callback_query_handler(lambda c: c.data == "supports_by_profile")
async def cb_supports_by_profile(c: types.CallbackQuery):
    await c.answer()
    await send_supports_by_profile(c.message.chat.id)


# ==================== НОВЫЙ УМНЫЙ ФИЛЬТР ====================

# Список всех сфер для фильтра
FILTER_CATEGORIES = [
    "ИТ", "Технологии", "IT", "программирование", "цифровизация",
    "Сельское хозяйство", "агро", "фермер", "сельхоз",
    "Туризм", "гостеприимство", "отель",
    "Производство", "завод", "промышленность",
    "Торговля", "розница", "опт",
    "Медицина", "здраво", "биотех",
    "Образование", "школа", "вуз", "курсы",
    "Креативные индустрии", "дизайн", "кино", "музыка",
    "Строительство", "недвижимость",
    "Транспорт", "логистика"
]

# Хранилище выбранных фильтров для каждого пользователя
user_filters = {}  # chat_id → set выбранных категорий

def build_filter_keyboard(selected: set) -> InlineKeyboardMarkup:
    kb = InlineKeyboardMarkup(row_width=2)
    for cat in ["ИТ", "Сельское хозяйство", "Туризм", "Производство", "Торговля", "Медицина", "Образование", "Креативные индустрии"]:
        emoji = "✅" if cat in selected else "⚪️"
        kb.add(InlineKeyboardButton(f"{emoji} {cat}", callback_data=f"filter_toggle:{cat}"))
    
    row = []
    if selected:
        row.append(InlineKeyboardButton("🗑️ Очистить всё", callback_data="filter_clear"))
    row.append(InlineKeyboardButton("🔍 Показать результаты", callback_data="filter_search"))
    kb.row(*row)
    
    kb.add(InlineKeyboardButton("◀️ Назад в меню", callback_data="back_to_menu"))
    return kb


# Храним выбранные фильтры для каждого пользователя
user_filters = {}  # chat_id → set выбранных категорий

# Основные категории (можно добавить свои)
CATEGORIES = [
    "ИТ", "Сельское хозяйство", "Туризм", "Производство",
    "Торговля", "Медицина", "Образование", "Креативные индустрии"
]

def build_filter_kb(selected: set) -> InlineKeyboardMarkup:
    kb = InlineKeyboardMarkup(row_width=2)
    for cat in CATEGORIES:
        emoji = "✅" if cat in selected else "⬜"
        kb.add(InlineKeyboardButton(f"{emoji} {cat}", callback_data=f"filter_{cat}"))
    
    row = []
    if selected:
        row.append(InlineKeyboardButton("🗑️ Сброс", callback_data="filter_clear"))
    row.append(InlineKeyboardButton("🔍 Найти", callback_data="filter_go"))
    kb.row(*row)
    kb.add(InlineKeyboardButton("◀️ Назад", callback_data="back_menu"))
    return kb

# Загрузка последних данных (у тебя уже есть похожая — используем её)
def get_all_supports() -> List[Dict]:
    files = [f for f in os.listdir(DATA_DIR) if f.startswith("supports_all_") and f.endswith(".json")]
    if not files:
        return []
    latest = sorted(files)[-1]
    try:
        with open(DATA_DIR / latest, "r", encoding="utf-8") as f:
            data = json.load(f)
            return data if isinstance(data, list) else []
    except:
        return []

@dp.callback_query_handler(lambda c: c.data == "supports_manual")
async def manual_filter_start(callback: types.CallbackQuery):
    chat_id = callback.message.chat.id
    user_filters[chat_id] = set()
    await callback.message.edit_text(
        "Выберите интересующие вас сферы:\n"
        "Можно выбрать несколько → нажмите на нужные:",
        reply_markup=build_filter_kb(set())
    )
    await callback.answer()

@dp.callback_query_handler(lambda c: c.data and c.data.startswith("filter_") and c.data != "filter_clear" and c.data != "filter_go")
async def toggle_category(callback: types.CallbackQuery):
    chat_id = callback.message.chat.id
    cat = callback.data.split("_", 1)[1]
    
    if chat_id not in user_filters:
        user_filters[chat_id] = set()
    
    if cat in user_filters[chat_id]:
        user_filters[chat_id].remove(cat)
    else:
        user_filters[chat_id].add(cat)
    
    await callback.message.edit_reply_markup(reply_markup=build_filter_kb(user_filters[chat_id]))
    await callback.answer(f"{cat} — {'включено' if cat in user_filters[chat_id] else 'выключено'}")

@dp.callback_query_handler(lambda c: c.data == "filter_clear")
async def filter_clear(callback: types.CallbackQuery):
    chat_id = callback.message.chat.id
    user_filters[chat_id] = set()
    await callback.message.edit_reply_markup(reply_markup=build_filter_kb(set()))
    await callback.answer("Сброшено")

@dp.callback_query_handler(lambda c: c.data == "filter_go")
async def filter_search(callback: types.CallbackQuery):
    chat_id = callback.message.chat.id
    selected = user_filters.get(chat_id, set())
    
    if not selected:
        await callback.answer("Выберите хотя бы одну сферу!", show_alert=True)
        return

    all_items = get_all_supports()
    if not all_items:
        await callback.message.edit_text("База мер пустая. Попробуйте позже или нажмите «Обновить базу».")
        return

    results = []
    for item in all_items:
        title = item.get("title", "").lower()
        if any(cat.lower() in title for cat in selected):
            results.append(item)

    if not results:
        await callback.message.edit_text(
            f"Ничего не найдено по выбранным сферам:\n{', '.join(selected)}\n\nПопробуйте другие категории.",
            reply_markup=InlineKeyboardMarkup().add(
                InlineKeyboardButton("◀️ Вернуться к фильтру", callback_data="supports_manual")
            )
        )
        return

    # Пагинация
    pages = list(chunk_data(results, PAGE_SIZE))
    user_pages[chat_id] = {"page": 0, "pages": pages, "type": "filter"}

    await callback.message.delete()
    await send_supports_page_html(
        chat_id,
        pages,
        0,
        title=f"Найдено: {', '.join(selected)} ({len(results)} шт)"
    )
    await callback.answer()

@dp.callback_query_handler(lambda c: c.data == "back_menu")
async def back_to_supports_menu(callback: types.CallbackQuery):
    kb = InlineKeyboardMarkup(row_width=1)
    kb.add(InlineKeyboardButton("По моему профилю", callback_data="supports_by_profile"))
    kb.add(InlineKeyboardButton("Все меры (общий список)", callback_data="supports_all"))
    kb.add(InlineKeyboardButton("Ручной фильтр/Поиск", callback_data="supports_manual"))
    kb.add(InlineKeyboardButton("Обновить базу", callback_data="supports_update"))
    await callback.message.edit_text("Выберите действие:", reply_markup=kb)
    await callback.answer()

# ==================================================================

@dp.callback_query_handler(lambda c: c.data and c.data.startswith("filter_toggle:"))
async def toggle_filter(callback: types.CallbackQuery):
    chat_id = callback.message.chat.id
    category = callback.data.split(":", 1)[1]
    
    if chat_id not in user_filters:
        user_filters[chat_id] = set()
    
    if category in user_filters[chat_id]:
        user_filters[chat_id].remove(category)
    else:
        user_filters[chat_id].add(category)
    
    await callback.message.edit_reply_markup(reply_markup=build_filter_keyboard(user_filters[chat_id]))
    await callback.answer(f"{category} — {'включено' if category in user_filters[chat_id] else 'выключено'}")

@dp.callback_query_handler(lambda c: c.data == "filter_clear")
async def clear_filters(callback: types.CallbackQuery):
    chat_id = callback.message.chat.id
    user_filters[chat_id] = set()
    await callback.message.edit_reply_markup(reply_markup=build_filter_keyboard(set()))
    await callback.answer("Фильтры очищены")

@dp.callback_query_handler(lambda c: c.data == "filter_search")
async def perform_filter_search(callback: types.CallbackQuery):
    chat_id = callback.message.chat.id
    selected = user_filters.get(chat_id, set())
    
    if not selected:
        await callback.answer("Сначала выберите хотя бы одну сферу!", show_alert=True)
        return
    
    items = load_latest_supports()  # у тебя уже есть эта функция
    if not items:
        await callback.message.edit_text("База пуста. Попробуйте позже.")
        return
    
    # Поиск по выбранным категориям
    results = []
    keywords = [cat.lower() for cat in selected]
    for item in items:
        title = item.get("title", "").lower()
        if any(kw in title for kw in keywords):
            results.append(item)
    
    if not results:
        await callback.message.edit_text(
            f"По вашему фильтру ничего не найдено :(\n"
            f"Выбрано: {', '.join(selected)}",
            reply_markup=InlineKeyboardMarkup().add(
                InlineKeyboardButton("◀️ Вернуться к фильтру", callback_data="supports_manual")
            )
        )
        return
    
    # Показываем с пагинацией
    pages = list(chunk_data(results, PAGE_SIZE))
    user_pages[chat_id] = {"page": 0, "pages": pages, "type": "filtered"}
    
    await callback.message.delete()
    await send_supports_page_html(
        chat_id,
        pages,
        0,
        title=f"Результаты: {', '.join(selected)}"
    )
    await callback.answer()

@dp.callback_query_handler(lambda c: c.data == "back_to_menu")
async def back_to_main_menu(callback: types.CallbackQuery):
    kb = InlineKeyboardMarkup(row_width=1)
    kb.add(InlineKeyboardButton("По моему профилю", callback_data="supports_by_profile"))
    kb.add(InlineKeyboardButton("Все меры (общий список)", callback_data="supports_all"))
    kb.add(InlineKeyboardButton("Ручной фильтр/Поиск", callback_data="supports_manual"))
    kb.add(InlineKeyboardButton("Обновить базу", callback_data="supports_update"))
    await callback.message.edit_text("Выберите вариант:", reply_markup=kb)
    await callback.answer()

# =========================================================
@dp.callback_query_handler(lambda c: c.data == "supports_update")
async def cb_supports_update(c: types.CallbackQuery):
    await c.answer("Запускаю обновление данных...")
    try:
        res = await update_supports_data()
        await safe_send(c.message.chat.id, f"✅ Обновление завершено. Найдено {len(res)} записей.")
    except Exception:
        logger.exception("update_supports_data failed")
        await safe_send(c.message.chat.id, "❌ Ошибка при обновлении. Смотри логи.")


# ---------------- Supports listing and filtering (existing) ----------------
@dp.callback_query_handler(lambda c: c.data == "supports")
async def supports_callback(callback: types.CallbackQuery):
    await supports_cmd(callback.message)
    await callback.answer()


@dp.message_handler(commands=["supports"])
async def supports_cmd(message: types.Message):
    logger.info("/supports for %s", message.from_user.id)
    # collect data files (prefer merged)
    merged_files = sorted([f for f in os.listdir(DATA_DIR) if f.startswith(MERGED_PREFIX) and f.endswith(".json")], reverse=True)
    files_to_search: List[Path] = []
    if merged_files:
        files_to_search.append(DATA_DIR / merged_files[0])
    else:
        files = sorted([f for f in os.listdir(DATA_DIR) if f.endswith(".json")], reverse=True)
        files_to_search.extend([DATA_DIR / f for f in files[:5]])
    data: List[Dict[str, str]] = []
    for path in files_to_search:
        try:
            with path.open(encoding="utf-8") as fp:
                try:
                    d = json.load(fp)
                except json.JSONDecodeError:
                    logger.warning("Broken JSON skipped: %s", path.name)
                    continue
            if isinstance(d, list):
                data.extend(d)
        except Exception:
            logger.exception("Failed to read %s", path)
    if not data:
        await safe_send(message.chat.id, "⚠️ Нет данных. Используй /update чтобы обновить.")
        return
    profile = get_profile(message.chat.id)
    # filter: regional first, then federal (default)
    if profile and profile.get("region"):
        region = profile.get("region", "").lower()
        regional = [m for m in data if region in (m.get("title","").lower() + " " + (m.get("source","").lower()))]
        others = [m for m in data if m not in regional]
        ordered = regional + others
    else:
        ordered = data
    pages = list(chunk_data(ordered, 5))
    user_pages[message.chat.id] = {"page": 0, "pages": pages}
    await send_supports_page_html(message.chat.id, pages, 0)


# ---------------- Update commands (/update, /force_update, /raw) (existing) ----------------
@dp.message_handler(commands=["update"])
async def update_cmd(message: types.Message):
    logger.info("/update by %s", message.from_user.id)
    try:
        await safe_send(message.chat.id, "♻️ Обновляю данные...")
    except Exception:
        pass
    try:
        res = await update_supports_data()
        await safe_send(message.chat.id, f"✅ Обновление завершено. Найдено {len(res)} записей.")
    except Exception:
        logger.exception("update_supports_data failed")
        await safe_send(message.chat.id, "❌ Ошибка при обновлении. Смотри логи.")


@dp.message_handler(commands=["force_update"])
async def force_update_cmd(message: types.Message):
    if not is_admin(message.from_user.id):
        await safe_send(message.chat.id, "Доступ запрещён.")
        return
    await update_cmd(message)


def is_safe_url(url: str) -> bool:
    try:
        p = urlparse(url)
        if p.scheme not in ("http", "https"):
            return False
        host = (p.hostname or "").lower()
        if not host:
            return False
        # block local / private hosts (simple check)
        if host.startswith("localhost") or host.startswith("127.") or host.startswith("10.") or host.startswith("192.168.") or host.startswith("172."):
            return False
        return True
    except Exception:
        return False


@dp.message_handler(commands=["raw"])
async def raw_cmd(message: types.Message):
    if not is_admin(message.from_user.id):
        await safe_send(message.chat.id, "Доступ запрещён.")
        return
    parts = (message.text or "").split(maxsplit=1)
    if len(parts) < 2:
        await safe_send(message.chat.id, "Использование: /raw <url>")
        return
    url = parts[1].strip()
    if not is_safe_url(url):
        await safe_send(message.chat.id, "Неподдерживаемый или небезопасный URL.")
        return
    await safe_send(message.chat.id, f"Fetching {html_escape(url)} ...")
    if GLOBAL_SESSION is None:
        await safe_send(message.chat.id, "HTTP session unavailable.")
        return
    html = await fetch_html(GLOBAL_SESSION, url)
    if not html:
        await safe_send(message.chat.id, "Не удалось получить HTML (403/404/сеть).")
        return
    snippet = html[:2000]
    try:
        await safe_send(message.chat.id, f"HTML snippet ({len(html)} bytes):\n\n{html_escape(snippet)}", parse_mode="HTML")
    except CantParseEntities:
        await safe_send(message.chat.id, "Получен HTML (не удалось корректно отобразить).")
def load_supports_data():
    """
    Загружает самый свежий файл supports_all_YYYYMMDD.json
    """
    if not os.path.exists(DATA_DIR):
        return []

    files = sorted(
        f for f in os.listdir(DATA_DIR)
        if f.startswith("supports_all_") and f.endswith(".json")
    )

    if not files:
        return []

    latest = os.path.join(DATA_DIR, files[-1])

    try:
        with open(latest, "r", encoding="utf-8") as f:
            data = json.load(f)
            return data if isinstance(data, list) else []
    except Exception as e:
        logger.error(f"Failed to load supports data: {e}")
        return []

def search_supports(query: str, limit: int = 10):
    query = query.lower().strip()
    if not query:
        return []

    data = load_supports_data()
    results = []

    for entry in data:
        haystack = (
            f"{entry.get('title', '')} {entry.get('description', '')}"
        ).lower()

        if query in haystack:
            title = html_escape(entry.get("title", "Без названия"))
            url = entry.get("url")
            src = entry.get("source", "Источник")

            if url:
                results.append(
                    f"🔹 <b>{title}</b>\n"
                    f"🔗 <a href=\"{html_escape(url, quote=True)}\">Перейти на сайт</a>\n"
                )
            else:
                results.append(
                    f"🔹 <b>{title}</b>\n"
                )

            if len(results) >= limit:
                break

    return results

    """
    Поиск мер поддержки по тексту.
    Возвращает список HTML-строк.
    """
    query = query.lower().strip()
    if not query:
        return []

    data = load_supports_data()  # твоя существующая функция
    results = []

    for entry in data:
        text = f"{entry.get('title', '')} {entry.get('description', '')}".lower()
        if query in text:
            title = html_escape(entry.get("title", "Без названия"))
            url = entry.get("url")
            src = entry.get("source", "Источник")

            if url:
                results.append(
                    f"🔹 <b>{title}</b>\n"
                    f"🔗 <a href=\"{html_escape(url, quote=True)}\">Перейти на сайт</a>\n"
                )
            else:
                results.append(
                    f"🔹 <b>{title}</b>\n"
                )

            if len(results) >= limit:
                break

    return results


@dp.callback_query_handler(lambda c: c.data == "supports_all")
async def supports_all(callback: types.CallbackQuery):
    await callback.answer()

    items = load_supports_data()
    if not items:
        await safe_send(callback.message.chat.id, "База пока пуста. Нажмите «Обновить базу».")
        return

    # Дедупликация (на всякий случай, если в merged есть дубли)
    seen = set()
    unique_items = []
    for item in items:
        key = item.get("url") or item.get("title", "")
        if key not in seen:
            seen.add(key)
            unique_items.append(item)

    pages = list(chunk_data(unique_items, PAGE_SIZE))  # PAGE_SIZE = 5
    if not pages:
        await safe_send(callback.message.chat.id, "База пуста.")
        return

    # Сохраняем в кэш пагинации
    user_pages[callback.message.chat.id] = {
        "page": 0,
        "pages": pages,
        "type": "all_supports"  # можно использовать для разных типов, если захочешь
    }

    await send_supports_page_html(callback.message.chat.id, pages, 0)
# ---------------- Search: FSM-based ----------------
@dp.message_handler(state=SearchState.waiting_query)
async def process_search(message: types.Message, state: FSMContext):
    query = (message.text or "").strip()

    if not query:
        await safe_send(
            message.chat.id,
            "⚠️ Введите текст для поиска:",
            reply_markup=MAIN_REPLY_KB
        )
        return

    results = search_supports(query)

    if not results:
        # ✅ состояние остаётся активным
        await safe_send(
            message.chat.id,
            "😔 Ничего не найдено. Введите другой запрос или выберите действие ↓",
            reply_markup=MAIN_REPLY_KB
        )
        return

    text = "🔎 <b>Результаты поиска:</b>\n\n" + "\n\n".join(results)

    await safe_send(
        message.chat.id,
        text,
        parse_mode="HTML",
        disable_web_page_preview=True,
        reply_markup=MAIN_REPLY_KB
    )

    # ✅ FSM НЕ закрываем
    await safe_send(
        message.chat.id,
        "🔍 Введите новый поисковый запрос или выберите действие в меню ↓",
        reply_markup=MAIN_REPLY_KB
    )

# ---------------- Safe send with fallback ----------------
async def safe_send(chat_id: int, text: str, **kwargs):
    """
    Send message, try to recover from CantParseEntities by escaping HTML and retrying without parse_mode.
    """
    try:
        return await bot.send_message(chat_id, text, **kwargs)
    except CantParseEntities as e:
        logger.warning("CantParseEntities: %s -> retry without parse_mode", e)
        fallback = re.sub(r"[<>]", "", text)
        return await bot.send_message(chat_id, fallback, **{k: v for k, v in kwargs.items() if k != "parse_mode"})


# ---------------- Startup / Shutdown ----------------
async def on_startup(dp_):
    global GLOBAL_CONNECTOR, GLOBAL_SESSION
    try:
        GLOBAL_CONNECTOR = aiohttp.TCPConnector(limit_per_host=8, ttl_dns_cache=300)
        GLOBAL_SESSION = aiohttp.ClientSession(connector=GLOBAL_CONNECTOR)
        logger.info("Global HTTP session created")
    except Exception:
        logger.exception("Failed creating global session; continuing without it")
        GLOBAL_SESSION = None
    # load profiles
    load_profiles()
    # schedule update job
    try:
        scheduler.add_job(update_supports_data, "interval", hours=SCHEDULE_HOURS, id="update_supports", coalesce=True, max_instances=1, misfire_grace_time=600)
        scheduler.start()
        logger.info("Scheduler started (every %d hours)", SCHEDULE_HOURS)
    except Exception:
        logger.exception("Failed to start scheduler")
    # run initial update in background
    if GLOBAL_SESSION:
        asyncio.create_task(update_supports_data())


async def on_shutdown(dp_):
    logger.info("Shutting down...")
    try:
        scheduler.shutdown(wait=False)
    except Exception:
        pass
    try:
        if GLOBAL_SESSION:
            await GLOBAL_SESSION.close()
    except Exception:
        pass
    try:
        await bot.close()
    except Exception:
        pass


# ---------------- Entrypoint ----------------
if __name__ == "__main__":
    logging.getLogger("aiogram").setLevel(logging.INFO)
    try:
        executor.start_polling(dp, skip_updates=True, on_startup=on_startup, on_shutdown=on_shutdown)
    except Unauthorized as e:
        logging.critical("🚨 INVALID TELEGRAM TOKEN")
        raise SystemExit(1)
    except NetworkError as e:
        logging.error("Network error when polling: %s", e)
    except Exception:
        logging.exception("Bot stopped with exception")
