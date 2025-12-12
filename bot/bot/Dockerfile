FROM python:3.11-slim

ENV DEBIAN_FRONTEND=noninteractive
# Обновим и установим procps (для pgrep/ps в healthcheck), curl и ca-certificates
RUN apt-get update \
  && apt-get install -y --no-install-recommends procps curl ca-certificates build-essential \
  && rm -rf /var/lib/apt/lists/*

WORKDIR /app

# Копируем зависимости сначала, чтобы кешировать pip install
COPY requirements.txt .

RUN pip install --no-cache-dir -r requirements.txt

# Копируем приложение
COPY . .

# Создадим папку для данных, если её не смонтировали
RUN mkdir -p /app/data && chown -R root:root /app

# Рекомендуем запускать от root внутри контейнера (упрощает права на volume).
# Если требуется non-root — можно добавить пользователя и менять права.

CMD ["python3", "bot.py"]