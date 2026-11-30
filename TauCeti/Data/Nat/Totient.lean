/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.IntervalCases

/-!
# Euler products and small values of the totient

Mathlib's `Nat.totient_eq_one_iff` says that `φ(n) = 1` exactly for `n = 1` and `n = 2`. This file
specialises it to prime powers: `φ(p ^ k) = 1` exactly when `k = 0`, or `p = 2` and `k = 1`. It
also lists the `n` with `φ(n) ≤ 2`, which are the orders of the roots of unity of degree at most
two over `ℚ`. It also writes Mathlib's product formula `Nat.totient_eq_mul_prod_factors` in
the reciprocal form used for Euler products, over any field in which `n` does not vanish. The
totients of the positive powers of a prime are strictly increasing, and
`φ(ℓ ^ (m + 1)) = ℓ ^ m φ(ℓ)` for every `ℓ`.

## Main results

* `Nat.strictMono_totient_prime_pow_succ`: `φ(p ^ (k + 1))` strictly increases with `k`
  for prime `p`.
* `TauCeti.Nat.totient_prime_pow_eq_one_iff`: for a prime `p`, `φ(p ^ k) = 1` iff `k = 0`, or
  `p = 2` and `k = 1`.
* `TauCeti.Nat.totient_le_two_iff`: `φ(n) ≤ 2` iff `n ∈ {0, 1, 2, 3, 4, 6}`.
* `TauCeti.Nat.prod_inv_one_sub_inv_eq_div_totient`: if `n` is nonzero in the field `K`, then
  `∏_{p ∣ n} (1 - 1 / p)⁻¹ = n / φ(n)` in `K`.
* `Nat.totient_mul_of_primeFactors_subset`: if `k` introduces no new prime factors into `n`,
  then `φ(nk) = k φ(n)`.
* `Nat.totient_pow_succ`: `φ(ℓ ^ (m + 1)) = ℓ ^ m φ(ℓ)` for every `ℓ`.
* `Nat.Coprime.mul_div_totient_mul`: for coprime `m` and `n`,
  `m n / φ(m n) = (m / φ(m)) (n / φ(n))`.
-/

public section

namespace TauCeti.Nat

/-- For a prime `p`, the totient of `p ^ k` is one exactly when `k = 0`, or `p = 2` and `k = 1`. -/
theorem totient_prime_pow_eq_one_iff {p k : ℕ} (hp : p.Prime) :
    (p ^ k).totient = 1 ↔ k = 0 ∨ p = 2 ∧ k = 1 := by
  rw [Nat.totient_eq_one_iff, Nat.pow_eq_one, Nat.Prime.pow_eq_iff Nat.prime_two]
  simp [hp.ne_one]

/-- **The integers of totient at most two** are `0, 1, 2, 3, 4` and `6`. A prime factor `p ≥ 5`,
a factor `8` or `9`, or the factor `12` of `n` would contribute a divisor of `φ(n)` larger than
two. -/
theorem totient_le_two_iff {n : ℕ} :
    n.totient ≤ 2 ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  refine ⟨fun h => ?_, by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl rfl
  -- Every divisor of `n` also has totient at most two.
  have hdvd : ∀ m, m ∣ n → m.totient ≤ 2 := fun m hm =>
    (Nat.le_of_dvd (Nat.totient_pos.2 hn) (Nat.totient_dvd_of_dvd hm)).trans h
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  obtain ⟨b, k, hk3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.pos.ne' 3 (by norm_num)
  -- The part `k` prime to `6` is `1`: a prime factor `p` of it has `p - 1 ≤ 2`.
  obtain rfl : k = 1 := by
    refine Nat.eq_one_iff_not_exists_prime_dvd.2 fun p hp hpk => ?_
    have h2 := hdvd p (Dvd.dvd.mul_left (Dvd.dvd.mul_left hpk _) _)
    rw [Nat.totient_prime hp] at h2
    have hp2 := hp.two_le
    obtain rfl | rfl : p = 2 ∨ p = 3 := by omega
    · exact Nat.not_even_iff_odd.2 hm (even_iff_two_dvd.2 (Dvd.dvd.mul_left hpk _))
    · exact hk3 hpk
  have ha : a ≤ 2 := by
    by_contra! ha
    exact absurd (hdvd 8 (Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 ha) _)) (by decide)
  have hb : b ≤ 1 := by
    by_contra! hb
    exact absurd (hdvd 9 (Dvd.dvd.mul_left (Dvd.dvd.mul_right (Nat.pow_dvd_pow 3 hb) _) _))
      (by decide)
  interval_cases a <;> interval_cases b <;> revert h <;> decide

/-- The Euler factor of the primes of `n` is `n / φ(n)`: the reciprocal form of Mathlib's
`Nat.totient_eq_mul_prod_factors`, in any field in which `n` does not vanish. -/
theorem prod_inv_one_sub_inv_eq_div_totient {K : Type*} [Field K] {n : ℕ} (hn : (n : K) ≠ 0) :
    ∏ p ∈ n.primeFactors, (1 - (p : K)⁻¹)⁻¹ = n / n.totient := by
  have h := congrArg (Nat.cast : ℕ → K) (Nat.totient_mul_prod_primeFactors n)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod,
    Finset.prod_congr rfl fun p hp ↦ Nat.cast_pred (Nat.prime_of_mem_primeFactors hp).pos] at h
  -- The primes of `n` do not vanish in `K`, since `n` does not.
  have hp : ∏ p ∈ n.primeFactors, (p : K) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact fun h0 ↦ hn (zero_dvd_iff.1 (h0 ▸ Nat.cast_dvd_cast (Nat.prod_primeFactors_dvd n)))
  rw [eq_div_of_mul_eq hp h, div_div_eq_mul_div, mul_div_mul_left _ _ hn,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp' ↦ ?_
  rw [← one_div (p : K), one_sub_div (Finset.prod_ne_zero_iff.1 hp p hp'), inv_div]

end TauCeti.Nat

namespace Nat

/-- The totients of the positive powers of a prime are strictly increasing. -/
theorem strictMono_totient_prime_pow_succ {p : ℕ} (hp : p.Prime) :
    StrictMono fun k : ℕ ↦ (p ^ (k + 1)).totient := by
  simp only [totient_prime_pow_succ hp]
  exact (pow_right_strictMono₀ hp.one_lt).mul_const (Nat.sub_pos_of_lt hp.one_lt)

/-- Multiplying `n` by a factor `k` supported on the primes of `n` multiplies its totient by `k`.
The formula includes `n = 0` and `k = 0`. -/
theorem totient_mul_of_primeFactors_subset {n k : ℕ} (h : k.primeFactors ⊆ n.primeFactors) :
    (n * k).totient = k * n.totient := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rw [totient_eq_div_primeFactors_mul, primeFactors_mul hn hk, Finset.union_eq_left.mpr h,
    totient_eq_div_primeFactors_mul n, mul_comm n k, Nat.mul_div_assoc k (prod_primeFactors_dvd n),
    mul_assoc]

/-- `φ(ℓ ^ (m + 1)) = ℓ ^ m φ(ℓ)` for every `ℓ`, not only for primes as in Mathlib's
`Nat.totient_prime_pow_succ`. -/
theorem totient_pow_succ (ℓ m : ℕ) : (ℓ ^ (m + 1)).totient = ℓ ^ m * ℓ.totient := by
  rw [pow_succ', totient_mul_of_primeFactors_subset]
  cases m <;> simp [primeFactors_pow_succ]

/-- For coprime `m` and `n`, `m n / φ(m n) = (m / φ(m)) (n / φ(n))` in a division semiring: the
quotient `n / φ(n)` is multiplicative on coprime arguments. -/
theorem Coprime.mul_div_totient_mul {K : Type*} [DivisionSemiring K] {m n : ℕ}
    (h : m.Coprime n) :
    ((m * n : ℕ) : K) / (m * n).totient = (m : K) / m.totient * ((n : K) / n.totient) := by
  rw [totient_mul h, cast_mul, cast_mul,
    (cast_commute _ _).mul_div_mul_comm (cast_commute _ _).inv_right₀]

end Nat
