import os
from math import gcd, isqrt, prod

# Primes below 100, stripped by direct division before anything else.
SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
         59, 61, 67, 71, 73, 79, 83, 89, 97)
# Primes 101..997: one gcd against their product finds every such factor
# at once, far cheaper than 143 trial divisions on a large prime.
MID = (101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
       167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
       239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
       313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389,
       397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
       467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563,
       569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641,
       643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727,
       733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821,
       823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907,
       911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997)
PRIMORIAL = prod(MID)


def is_prime(n):
    """Deterministic Miller-Rabin for n < 2^64, tiered by size.

    Small tiers use the Jaeschke/Sorenson-Webster prime-base sets; the top
    tier uses the known seven bases that decide every n below 2^64, so the
    strong-pseudoprime and Carmichael traps cannot slip through.
    """
    if n < 4759123141:
        bases = (2, 7, 61) if n >= 3215031751 else (2, 3, 5, 7)
    elif n < 1152302898747:
        bases = (2, 3, 5, 7, 11)
    elif n < 341550071728321:
        bases = (2, 3, 5, 7, 11, 13, 17)
    else:
        bases = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
    d = n - 1
    r = (d & -d).bit_length() - 1
    d >>= r
    for a in bases:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho(n):
    """One nontrivial factor of composite n: Pollard-Brent, batched gcd.

    The constant and start vary with n, and restarts step the constant, so
    numbers built to defeat x^2+1 from 2 still split.
    """
    c = 1 + n % 89
    while True:
        y = 2 + n % 97
        r = 1
        q = 1
        g = 1
        ys = y
        x = y
        while g == 1:
            x = y
            # Advance r steps, unrolled eight at a time (r is a power of 2).
            if r >= 8:
                for _ in range(r >> 3):
                    y = (y * y + c) % n
                    y = (y * y + c) % n
                    y = (y * y + c) % n
                    y = (y * y + c) % n
                    y = (y * y + c) % n
                    y = (y * y + c) % n
                    y = (y * y + c) % n
                    y = (y * y + c) % n
            else:
                for _ in range(r):
                    y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                step = 128 if r - k > 128 else r - k
                if step == 128:
                    # Differences accumulate eight-wide before the mod:
                    # one reduction per eight steps instead of eight
                    # (sixteen-wide measured slower on hard semiprimes).
                    for _ in range(16):
                        y = (y * y + c) % n
                        d1 = x - y
                        y = (y * y + c) % n
                        d2 = x - y
                        y = (y * y + c) % n
                        d3 = x - y
                        y = (y * y + c) % n
                        d4 = x - y
                        y = (y * y + c) % n
                        d5 = x - y
                        y = (y * y + c) % n
                        d6 = x - y
                        y = (y * y + c) % n
                        d7 = x - y
                        y = (y * y + c) % n
                        q = q * d1 * d2 * d3 * d4 * d5 * d6 * d7 * (x - y) % n
                else:
                    for _ in range(step):
                        y = (y * y + c) % n
                        q = q * (x - y) % n
                g = gcd(q, n)
                k += step
            r <<= 1
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(x - ys, n)
        if g != n:
            return g
        c += 1


def sigma(n):
    """Sum of positive divisors of n, from its prime factorization."""
    res = 1
    for p in SMALL:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            res *= (p ** (e + 1) - 1) // (p - 1)
            if n == 1:
                return res
    g = gcd(n, PRIMORIAL)
    if g > 1:
        for p in MID:
            if g % p == 0:
                e = 0
                while n % p == 0:
                    n //= p
                    e += 1
                res *= (p ** (e + 1) - 1) // (p - 1)
                g //= p
                if g == 1:
                    break
        if n == 1:
            return res
    # Stack of (value, exponent multiplier); squares recurse on the root
    # with doubled exponents instead of sending a square to rho.
    fac = {}
    stack = [(n, 1)]
    while stack:
        m, mult = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            fac[m] = fac.get(m, 0) + mult
            continue
        s = isqrt(m)
        if s * s == m:
            stack.append((s, mult * 2))
            continue
        d = rho(m)
        stack.append((d, mult))
        stack.append((m // d, mult))
    for p, e in fac.items():
        res *= (p ** (e + 1) - 1) // (p - 1)
    return res


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    name = os.listdir(in_dir)[0]
    with open(os.path.join(in_dir, name), "rb") as f:
        nums = list(map(int, f.read().split()))
    cache = {}
    out = []
    for x in nums[1:1 + nums[0]]:
        v = cache.get(x)
        if v is None:
            v = cache[x] = sigma(x)
        out.append(str(v))
    out_name = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
    with open(os.path.join(out_dir, out_name), "w") as f:
        f.write("\n".join(out) + "\n")


main()
