/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Northcott

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Prime natural numbers: the `Fact` and `Northcott` instances on the subtype, the primes
prime to `6`, and gcd and lcm with a multiple by a prime

Mathlib's `Nat.Primes` is the subtype of prime natural numbers. Much of the prime-indexed API
(`ZMod p` as a field, the `p`-adic integers `ℤ_[p]`, Sylow theory) takes its prime as a natural
number `p : ℕ` together with an instance `[Fact p.Prime]`, so a family indexed by `Nat.Primes`, such
as `∀ p : Nat.Primes, ℤ_[p]`, can only be written once the primality of `(p : ℕ)` is available to
instance search. Mathlib supplies it only as a local instance
(`Mathlib/NumberTheory/Padics/HeightOneSpectrum.lean`); this module makes it global.
Only finitely many primes lie below any bound, so the coercion `Nat.Primes → ℕ` is `Northcott`;
this lets Mathlib's Northcott-indexed products, such as
`ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries`, be indexed by primes.

Arguments that treat the primes `2` and `3` separately, as for Weierstrass equations, need the
complementary fact that every other prime, that is, every prime `p ≥ 5`, does not divide `6`;
likewise an odd prime divides no power of `2`.
Dually, the only prime that a prime `p` divides is `p` itself, so the primes divisible by `p`
form the set `{p}`.

If `n ∣ m` but `q * n ∤ m` for a prime `q`, then `m` and `n` have the same `q`-part, hence so do
`q * m` and `q * n`; this pins down the gcd and lcm of `m` and `q * n`, which are used to compare
a level `q * n` with a multiple `q * m` of the same `q`-part, as for congruence subgroups.

For coprime natural bases `b ≤ a`, a prime dividing `a ^ n - b ^ n` with `n > 0` divides
neither base; this ensures that their ratio modulo the prime is a unit.

Every `m ≥ 3` is divisible by a prime power `p ^ k ≥ 3`, which reduces congruences modulo `m`
to congruences modulo a prime power, as in Serre's and Minkowski's lemmas on elements of finite
order congruent to `1`.

## Main declarations

* `Nat.Prime.le_of_dvd_multiset_prod_of_forall_dvd_le`: a prime dividing a nonzero multiset
  product is at most any common upper bound on the factors it divides.
* `Nat.Primes.instFactPrime`: for `p : Nat.Primes`, the instance `Fact (p : ℕ).Prime`.
* `Nat.Primes.instNorthcottCoe`: only finitely many primes lie below any bound.
* `Nat.Prime.not_dvd_six_of_five_le`: a prime `p ≥ 5` does not divide `6`.
* `Nat.Prime.not_dvd_two_pow`: an odd prime does not divide a power of `2`.
* `Nat.Prime.prime_and_dvd_iff_eq`: the only prime divisible by a prime `p` is `p` itself.
* `Nat.Prime.gcd_mul_eq_of_dvd_of_not_mul_dvd`, `Nat.Prime.lcm_mul_eq_of_dvd_of_not_mul_dvd`:
  if `n ∣ m` and `q * n ∤ m`, then `gcd m (q * n) = n` and `lcm m (q * n) = q * m`.
* `Nat.Prime.dvd_gcd_of_dvd_pow_sub_pow_of_dvd_mul`: a prime dividing both
  `a ^ n - b ^ n` and `a * b`, with `b ≤ a` and `n > 0`, divides `a.gcd b`.
* `Nat.Coprime.not_dvd_mul_of_dvd_pow_sub_pow`: for coprime natural bases `b ≤ a`, prime
  divisors of `a ^ n - b ^ n` with `n > 0` do not divide the product of the bases.
* `Nat.ne_zero_of_forall_prime_dvd`: if `m ≠ 0` and every prime divisor of `n` divides `m`, then
  `n ≠ 0`.
* `Nat.pow_sub_one_pos_of_forall_prime_dvd`: if `1 < q` and every prime divisor of `n` divides
  `q - 1`, then `0 < q ^ n - 1`.
* `Nat.exists_prime_pow_dvd_of_three_le`: every `m ≥ 3` is divisible by a prime power
  `p ^ k ≥ 3`.
-/

public section

/-- A prime dividing a nonzero product is bounded by any upper bound on the factors it divides. -/
theorem Nat.Prime.le_of_dvd_multiset_prod_of_forall_dvd_le {n p : ℕ} {A : Multiset ℕ}
    (hp : p.Prime) (hprod : A.prod ≠ 0) (hbound : ∀ a ∈ A, p ∣ a → a ≤ n)
    (hdvd : p ∣ A.prod) : p ≤ n := by
  obtain ⟨a, ha, hpa⟩ := hp.prime.exists_mem_multiset_dvd hdvd
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hprod (Multiset.prod_eq_zero ha)
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hpa).trans (hbound a ha hpa)

/-- A prime, as an element of the subtype `Nat.Primes`, is prime: the `Fact` instance under which
the prime-indexed API, for instance the `p`-adic integers `ℤ_[p]`, can be used for `p : Nat.Primes`.
-/
instance Nat.Primes.instFactPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩

/-- Only finitely many primes lie below any bound. -/
instance Nat.Primes.instNorthcottCoe : Northcott fun p : Nat.Primes ↦ (p : ℕ) where
  finite_le b := (Set.finite_le_nat b).preimage Nat.Primes.coe_nat_injective.injOn

/-- **A prime at least `5` does not divide `6`**: the primes dividing `6` are `2` and `3`. -/
theorem Nat.Prime.not_dvd_six_of_five_le {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : ¬ p ∣ 6 :=
  fun h => by
    have := Nat.le_of_dvd (by decide) h
    obtain rfl | rfl : p = 5 ∨ p = 6 := by omega
    · omega
    · exact absurd hp (by decide)

/-- An odd prime does not divide a power of `2`. -/
theorem Nat.Prime.not_dvd_two_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ) : ¬ p ∣ 2 ^ m :=
  fun h ↦ hp2 (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two h)

/-- The only prime divisible by a prime `p` is `p` itself. -/
theorem Nat.Prime.prime_and_dvd_iff_eq {p q : ℕ} (hp : p.Prime) : q.Prime ∧ p ∣ q ↔ q = p :=
  ⟨fun ⟨hq, hpq⟩ ↦ ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq).symm,
    by rintro rfl; exact ⟨hp, dvd_rfl⟩⟩

/-- If `n ∣ m` and `q * n ∤ m` for a prime `q`, then `gcd m (q * n) = n`. -/
theorem Nat.Prime.gcd_mul_eq_of_dvd_of_not_mul_dvd {q n m : ℕ} (hq : q.Prime) (hnm : n ∣ m)
    (hqnm : ¬q * n ∣ m) : Nat.gcd m (q * n) = n := by
  obtain ⟨t, rfl⟩ := hnm
  have hqt : Nat.Coprime t q := Nat.Coprime.symm <| (Nat.Prime.coprime_iff_not_dvd hq).mpr
    fun h ↦ hqnm (by rw [mul_comm q n]; exact mul_dvd_mul_left n h)
  rw [mul_comm q n, Nat.gcd_mul_left, hqt.gcd_eq_one, mul_one]

/-- If `n ∣ m` and `q * n ∤ m` for a prime `q`, then `lcm m (q * n) = q * m`. -/
theorem Nat.Prime.lcm_mul_eq_of_dvd_of_not_mul_dvd {q n m : ℕ} (hq : q.Prime) (hnm : n ∣ m)
    (hqnm : ¬q * n ∣ m) : Nat.lcm m (q * n) = q * m := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact hqnm (by simpa using hnm)
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) ?_
  have := Nat.gcd_mul_lcm m (q * n)
  rw [hq.gcd_mul_eq_of_dvd_of_not_mul_dvd hnm hqnm] at this
  rw [this, Nat.mul_left_comm, Nat.mul_comm m, Nat.mul_left_comm]

namespace Nat

/-- A prime dividing both a positive-index difference of powers and the product of the
bases divides their gcd. The inequality prevents truncation of natural subtraction. -/
theorem Prime.dvd_gcd_of_dvd_pow_sub_pow_of_dvd_mul {p : ℕ} (hp : p.Prime)
    {a b n : ℕ} (hba : b ≤ a) (hn : 0 < n) (hdiv : p ∣ a ^ n - b ^ n)
    (hmul : p ∣ a * b) : p ∣ a.gcd b := by
  have hle := Nat.pow_le_pow_left hba n
  rcases hp.dvd_mul.mp hmul with ha | hb
  · exact Nat.dvd_gcd ha (hp.dvd_of_dvd_pow
      ((Nat.dvd_sub_iff_right hle (ha.pow hn.ne')).mp hdiv))
  · exact Nat.dvd_gcd (hp.dvd_of_dvd_pow
      ((Nat.dvd_sub_iff_left hle (hb.pow hn.ne')).mp hdiv)) hb

/-- A prime divisor of a positive-index difference of powers of coprime bases divides
neither base. The inequality prevents truncation of natural subtraction. -/
theorem Coprime.not_dvd_mul_of_dvd_pow_sub_pow {a b n p : ℕ} (hab : a.Coprime b)
    (hp : p.Prime) (hba : b ≤ a) (hn : 0 < n) (hdiv : p ∣ a ^ n - b ^ n) :
    ¬ p ∣ a * b := by
  intro hmul
  have h := hp.dvd_gcd_of_dvd_pow_sub_pow_of_dvd_mul hba hn hdiv hmul
  rw [hab.gcd_eq_one] at h
  exact hp.not_dvd_one h

/-- If `m ≠ 0` and every prime divisor of `n` divides `m`, then `n ≠ 0`. -/
theorem ne_zero_of_forall_prime_dvd {m n : ℕ} (hm : m ≠ 0)
    (h : ∀ r, r.Prime → r ∣ n → r ∣ m) : n ≠ 0 := by
  rintro rfl
  obtain ⟨r, hmr, hrp⟩ := Nat.exists_infinite_primes (m + 1)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (h r hrp (dvd_zero r))
  omega

/-- If `1 < q` and every prime divisor of `n` divides `q - 1`, then `0 < q ^ n - 1`. -/
theorem pow_sub_one_pos_of_forall_prime_dvd {q n : ℕ} (hq : 1 < q)
    (hdvd : ∀ r, r.Prime → r ∣ n → r ∣ q - 1) : 0 < q ^ n - 1 :=
  Nat.sub_pos_of_lt
    (Nat.one_lt_pow (ne_zero_of_forall_prime_dvd (Nat.sub_ne_zero_of_lt hq) hdvd) hq)

/-- Every natural number `m ≥ 3` is divisible by a prime power `p ^ k ≥ 3`: `m` itself if it is
a power of `2`, and an odd prime factor of `m` otherwise. -/
theorem exists_prime_pow_dvd_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    ∃ p k : ℕ, p.Prime ∧ 3 ≤ p ^ k ∧ p ^ k ∣ m := by
  rcases m.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨k, rfl⟩ | ⟨p, hp, hd, ho⟩
  · exact ⟨2, k, prime_two, hm, dvd_rfl⟩
  · exact ⟨p, 1, hp, by simpa only [pow_one] using hp.odd_iff.mp ho, by simpa only [pow_one]⟩

end Nat
