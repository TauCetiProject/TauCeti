/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Case analysis on prime powers, and divisibility between them

Mathlib's `Nat.Primes.prodNatEquiv` identifies the prime powers with the pairs `(p, k)` of a
prime and a natural number, via `(p, k) ↦ p ^ (k + 1)`. This gives an eliminator: to prove a
statement about every natural number `n`, it suffices to prove it for each `p ^ (k + 1)` with
`p` prime, and for each `n` that is not a prime power. Arithmetic functions supported on prime
powers, such as the von Mangoldt function or the coefficients of the logarithm of an Euler
product, are naturally handled this way.

Divisibility between powers of primes is decided by the bases and exponents: for primes `p` and
`q` and `j ≠ 0`, `q ^ j ∣ p ^ k` exactly when `p = q` and `j ≤ k`.

## Main results

* `Nat.primePow_induction`: to prove a statement about every natural number `n`, treat
  separately `n = p ^ (k + 1)` for a prime `p` and `k : ℕ`, and `n` not a prime power; usable
  with `induction n using`.
* `Nat.prime_pow_dvd_prime_pow_iff`: `q ^ j ∣ p ^ k ↔ p = q ∧ j ≤ k` for primes `p`, `q` and
  `j ≠ 0`.
-/

public section

namespace Nat

/-- **Case analysis on prime powers.** To prove a statement about every natural number, it
suffices to prove it for each `p ^ (k + 1)` with `p` prime, and for each number that is not a
prime power. -/
@[elab_as_elim]
theorem primePow_induction {motive : ℕ → Prop}
    (pow : ∀ (p : Nat.Primes) (k : ℕ), motive ((p : ℕ) ^ (k + 1)))
    (not_isPrimePow : ∀ n, ¬ IsPrimePow n → motive n) (n : ℕ) : motive n := by
  by_cases h : IsPrimePow n
  · obtain ⟨⟨p, k⟩, hpk⟩ := Primes.prodNatEquiv.surjective ⟨n, h⟩
    obtain rfl : (p : ℕ) ^ (k + 1) = n :=
      (Primes.coe_prodNatEquiv_apply p k).symm.trans (congrArg Subtype.val hpk)
    exact pow p k
  · exact not_isPrimePow n h

/-- A positive power `q ^ j` of a prime divides a power `p ^ k` of a prime exactly when `p = q`
and `j ≤ k`. -/
theorem prime_pow_dvd_prime_pow_iff {p q j k : ℕ} (hp : p.Prime) (hq : q.Prime) (hj : j ≠ 0) :
    q ^ j ∣ p ^ k ↔ p = q ∧ j ≤ k := by
  constructor
  · intro h
    obtain rfl : p = q :=
      ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow ((dvd_pow_self q hj).trans h))).symm
    exact ⟨rfl, (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h⟩
  · rintro ⟨rfl, hk⟩
    exact Nat.pow_dvd_pow p hk

end Nat
