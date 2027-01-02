/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Primorial
import TauCeti.NumberTheory.Bernoulli.Values
import TauCeti.NumberTheory.Padics.Measure.Smoothing.PadicUnit
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.PadicVal.Rat
import TauCeti.NumberTheory.Padics.PrimitiveRootModEq

/-!
# `p`-integrality of `B_k / k`

Let `p` be a prime. If `p - 1` does not divide `k`, then the divided Bernoulli number `B_k / k` is
a `p`-adic integer, even when `p` divides `k`. Indeed, for a unit `u` of `ℤ_p` the integral
smoothed Bernoulli measure `μ_u` has the moment `∫ x^(k-1) dμ_u = (1 - u^k) B_k / k`, and `1 - u^k`
is a unit when `u` reduces to a primitive root modulo `p`.

If `p - 1` divides `2k`, where `k ≥ 1`, then `B_{2k}` has `p`-adic valuation `-1` by the theorem of
von Staudt and Clausen. The two cases together give the denominators of the divided Bernoulli
numbers: for `k ≥ 1`, the exponent of `p` in the denominator of `B_{2k} / 4k` is `1 + v_p(4k)` if
`p - 1` divides `2k`, and `0` otherwise. This denominator is the order `w_{2k}(ℚ)` of
`H⁰(ℚ, ℚ/ℤ(2k))`.

## Main results

* `TauCeti.norm_bernoulli_div_le_one`: `‖B_k / k‖ ≤ 1` in `ℚ_p` for `p - 1 ∤ k`.
* `TauCeti.padicValRat_bernoulli_div_nonneg`: the same bound, for the `p`-adic valuation.
* `TauCeti.padicValRat_bernoulli_two_mul_div`: `v_p(B_{2k} / n) = -(1 + v_p(n))` for `p - 1 ∣ 2k`.
* `TauCeti.factorization_den_bernoulli_two_mul_div_four_mul`: the exponent of `p` in the
  denominator of `B_{2k} / 4k`.
* `TauCeti.not_dvd_primorial_add_one_mul`: for `0 < k` and `k + 2 ≤ p`, the prime `p` does not
  divide `primorial (k + 1) * k`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Theorem 5.10 and
  Corollary 5.14.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, Lemma 2.4.
-/

public section

namespace TauCeti

/-- For `0 < k` and `k + 2 ≤ p`, the prime `p` does not divide `P_{k+1} k`, where
`P_{k+1} = primorial (k + 1)`: every prime factor of `P_{k+1} k` is at most `k + 1 < p`. The number
`P_{k+1} k` clears the denominator of `B_k / k`. -/
theorem not_dvd_primorial_add_one_mul {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkp : k + 2 ≤ p) :
    ¬p ∣ primorial (k + 1) * k := by
  rw [hp.dvd_mul, hp.dvd_primorial_iff, not_or]
  exact ⟨by omega, fun h ↦ by have := Nat.le_of_dvd hk h; omega⟩

variable {p : ℕ} [Fact p.Prime]

/-- **`p`-integrality of `B_k / k`.** If `p - 1` does not divide `k`, then the divided Bernoulli
number `B_k / k` is a `p`-adic integer. Here `p` may divide `k`. -/
theorem norm_bernoulli_div_le_one {k : ℕ} (hk : ¬ p - 1 ∣ k) :
    ‖((bernoulli k / k : ℚ) : ℚ_[p])‖ ≤ 1 := by
  obtain ⟨u, hu⟩ := PadicInt.exists_unit_forall_isUnit_pow_sub_one p
  obtain _ | k := k
  · simp
  have hu : ‖1 - ((u : ℤ_[p]) : ℚ_[p]) ^ (k + 1)‖ = 1 := by
    rw [norm_sub_rev]
    exact_mod_cast PadicInt.isUnit_iff.1 (hu _ hk)
  -- `(1 - u ^ (k + 1)) B_(k+1) / (k + 1)` is a moment of an integral measure.
  have h := congrArg norm (Units.ordinaryMoment_padicSmoothedMeasure u k)
  rw [norm_mul, hu, one_mul] at h
  rw [Nat.cast_add_one, ← h]
  exact PadicInt.norm_le_one _

/-- If `p - 1` does not divide `k`, then `B_k / k` has nonnegative `p`-adic valuation. -/
theorem padicValRat_bernoulli_div_nonneg {k : ℕ} (hk : ¬ p - 1 ∣ k) :
    0 ≤ padicValRat p (bernoulli k / k) :=
  PadicInt.isInteger_ratCast_iff.1 (PadicInt.isInteger_iff_norm_le_one.2
    (norm_bernoulli_div_le_one hk))

/-- If `p - 1` divides `2k` and `k ≠ 0`, then `B_{2k} / n` has `p`-adic valuation `-(1 + v_p(n))`
for every `n ≠ 0`. This is the theorem of von Staudt and Clausen. -/
theorem padicValRat_bernoulli_two_mul_div {k n : ℕ} (hk : k ≠ 0) (hn : n ≠ 0)
    (hpk : p - 1 ∣ 2 * k) :
    padicValRat p (bernoulli (2 * k) / n) = -(1 + multiplicity p n : ℕ) := by
  rw [padicValRat.div (bernoulli_two_mul_ne_zero k) (Nat.cast_ne_zero.2 hn), padicValRat.of_nat,
    Bernoulli.padicValRat_bernoulli (Nat.pos_of_ne_zero hk) hpk]
  omega

/-- **The denominator of `B_{2k} / 4k`.** For `k ≠ 0`, the exponent of a prime `p` in the
denominator of `B_{2k} / 4k` is `1 + v_p(4k)` if `p - 1` divides `2k`, and `0` otherwise. -/
theorem factorization_den_bernoulli_two_mul_div_four_mul {k : ℕ} (hk : k ≠ 0) :
    (bernoulli (2 * k) / (4 * k)).den.factorization p =
      if p - 1 ∣ 2 * k then 1 + (4 * k).factorization p else 0 := by
  have hp : p.Prime := Fact.out
  have hcast : (4 * k : ℚ) = (4 * k : ℕ) := by push_cast; rfl
  rw [hcast, ← Nat.multiplicity_eq_factorization hp, ← padicValRat.toNat_neg]
  split_ifs with h
  · rw [padicValRat_bernoulli_two_mul_div hk (by omega) h, neg_neg, Int.toNat_natCast,
      Nat.multiplicity_eq_factorization hp]
  · -- The prime `p` is odd, so the additional factor `2` does not matter.
    have h2 : ¬ p ∣ 2 := fun h2 ↦ h <| by
      rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2]
      exact one_dvd _
    have hq : bernoulli (2 * k) / (4 * k : ℕ) = bernoulli (2 * k) / (2 * k : ℕ) / (2 : ℕ) := by
      push_cast
      field_simp
      norm_num
    have := padicValRat_bernoulli_div_nonneg h
    rw [hq, padicValRat.div (div_ne_zero (bernoulli_two_mul_ne_zero k) (by simpa using hk))
      (by norm_num), padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd h2]
    omega

end TauCeti
