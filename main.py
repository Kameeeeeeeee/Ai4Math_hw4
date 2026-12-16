from itertools import combinations
from math import comb


cases = 0
for m in range(13):
    for n in range(13):
        for r in range(m + n + 2):
            total = 0
            for i in range(r + 1):
                total += comb(m, i) * comb(n, r - i)

            if total != comb(m + n, r):
                raise ValueError(("Г1", m, n, r))
            cases += 1

failures = []
print(" n | Команд | S (перебор) | A (деление в начале)")
values = range(51)
for n in values:
    central = comb(2 * n, n)
    total = 0
    for i in range(n + 1):
        total += i * comb(n, i) ** 2
    if 2 * total != n * central:
        raise ValueError(("Г2", n))
    early = (n // 2) * central
    if total != early:
        failures.append(n)
    if n <= 6:
        teams = 0
        marked = 0
        for team in combinations(range(2 * n), n):
            teams += 1
            for player in team:
                if player < n:
                    marked += 1
        if teams != central or marked != total:
            raise ValueError(("перебор", n))
        print(f"{n:2} | {teams:6} | {marked:11} | {early:20}")

print()
print("Тождество Вандермонда. Проверено троек:", cases)
print("Взвешенная сумма. Проверено значений n:", len(values))
print("Расхождений при делении в начале:", len(failures))
print("Значения n, при которых S и A различаются:", *failures)