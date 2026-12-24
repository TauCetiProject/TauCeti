/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Bernoulli.Polynomials
public import TauCeti.RingTheory.PowerSeries.Binomial.Basic

/-!
# Bernoulli polynomials of arbitrary order

For a commutative `ℚ`-algebra `K`, the formal power
`(t / (exp t - 1)) ^ a` gives Bernoulli polynomials of order `a`.
This file introduces their coefficient formula and the foundational API needed by
higher-order identities. The order `a` is an element of `K`, so the construction includes
negative and non-integral orders.

The formal power is Tau Ceti's `PowerSeries.binomialPow`. The two identities for the
Bernoulli power series established here are the order `-1` formula and its reflection under
`X ↦ -X`.
-/

public section

open Finset
open PowerSeries

namespace TauCeti

section BernoulliOrder

variable {K : Type*} [CommRing K] [Algebra ℚ K] [BinomialRing K]

omit [BinomialRing K] in
private theorem rescale_neg_one_bernoulliPowerSeries :
    rescale (-1 : K) (bernoulliPowerSeries K) = exp K * bernoulliPowerSeries K := by
  obtain ⟨U, hU⟩ := exists_isUnit_exp_sub_one_eq_X_mul (R := K)
  have hB := bernoulliPowerSeries_mul_exp_sub_one K
  have hres := congrArg (rescale (-1 : K)) hB
  simp only [map_mul, map_sub, map_one, rescale_neg_one_X] at hres
  have hexp := rescale_exp_mul_rescale_neg_exp (1 : K)
  rw [rescale_one, RingHom.id_apply] at hexp
  have hprod : rescale (-1 : K) (bernoulliPowerSeries K) * (exp K - 1) =
      exp K * bernoulliPowerSeries K * (exp K - 1) := by
    linear_combination
      -exp K * hres + rescale (-1 : K) (bernoulliPowerSeries K) * hexp - exp K * hB
  rw [hU.2] at hprod
  apply mul_X_cancel
  apply hU.1.mul_right_cancel
  simpa [mul_assoc, mul_left_comm, mul_comm] using hprod

/-- The inverse Bernoulli power satisfies `X F⁻¹ = exp X - 1`, where
`F = t / (exp t - 1)`. -/
theorem X_mul_binomialPow_bernoulliPowerSeries_neg_one :
    X * (bernoulliPowerSeries K).binomialPow (-1 : K) = exp K - 1 := by
  have hB := bernoulliPowerSeries_mul_exp_sub_one K
  have hF : constantCoeff (bernoulliPowerSeries K) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, bernoulliPowerSeries, coeff_mk]
    simp
  have hinv : (bernoulliPowerSeries K).binomialPow (-1 : K) * bernoulliPowerSeries K = 1 :=
    by
      have h := binomialPow_neg_mul hF (1 : K)
      rwa [binomialPow_one hF] at h
  calc
    X * (bernoulliPowerSeries K).binomialPow (-1 : K) =
        (bernoulliPowerSeries K) * (exp K - 1) *
          (bernoulliPowerSeries K).binomialPow (-1 : K) := by rw [hB]
    _ = (bernoulliPowerSeries K).binomialPow (-1 : K) * bernoulliPowerSeries K *
        (exp K - 1) := by ring
    _ = exp K - 1 := by rw [hinv, one_mul]

/-- Reflection of the formal Bernoulli power. For `F = t / (exp t - 1)`,
`F(-t)^a = exp(a t) F(t)^a`. -/
theorem rescale_neg_one_binomialPow_bernoulliPowerSeries (a : K) :
    rescale (-1) ((bernoulliPowerSeries K).binomialPow a) =
      rescale a (exp K) * (bernoulliPowerSeries K).binomialPow a := by
  have hF : constantCoeff (bernoulliPowerSeries K) = 1 := by
    simp [bernoulliPowerSeries]
  rw [rescale_binomialPow hF, rescale_neg_one_bernoulliPowerSeries,
    binomialPow_mul]
  · rw [← subst_exp_smul_logOf (constantCoeff_exp) a]
    simp [logOf_exp, rescale_eq_subst]
  · simp
  · exact hF

/-- The Bernoulli polynomials of order `a`, defined by the coefficients of
`(t / (exp t - 1)) ^ a`. -/
noncomputable def higherOrderBernoulli (K : Type*) [CommRing K] [Algebra ℚ K] [BinomialRing K]
    (a : K) (n : ℕ) : Polynomial K :=
  ∑ k ∈ range (n + 1), Polynomial.C (((n.choose k * k.factorial : ℕ) : K) *
    PowerSeries.coeff k ((bernoulliPowerSeries K).binomialPow a)) *
      Polynomial.X ^ (n - k)

/-- The exponential generating function of the Bernoulli polynomials of order `a`.
`(t / (exp t - 1)) ^ a exp (x t) = ∑ Bₙ⁽ᵃ⁾(x) tⁿ / n!`. -/
theorem higherOrderBernoulli_generating_function (a x : K) :
    PowerSeries.mk (fun n => algebraMap ℚ K (1 / n.factorial) *
      (higherOrderBernoulli K a n).eval x) =
      (bernoulliPowerSeries K).binomialPow a * rescale x (exp K) := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, higherOrderBernoulli,
    Polynomial.eval_finsetSum, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h : algebraMap ℚ K (1 / n.factorial) * ((n.choose k * k.factorial : ℕ) : K) =
      algebraMap ℚ K (1 / (n - k).factorial) := by
    rw [← map_natCast (algebraMap ℚ K), ← map_mul]
    congr 1
    rw [← Nat.choose_mul_factorial_mul_factorial hk']
    have hc : (n.choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk').ne'
    push_cast
    field_simp
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  rw [← h]
  ring

/-- Order `1` recovers Mathlib's Bernoulli polynomials, mapped to `K`. -/
theorem higherOrderBernoulli_one (n : ℕ) :
    higherOrderBernoulli K (1 : K) n = (Polynomial.bernoulli n).map (algebraMap ℚ K) := by
  have h : (bernoulliPowerSeries K).binomialPow (1 : K) = bernoulliPowerSeries K :=
    binomialPow_one (by
      rw [← coeff_zero_eq_constantCoeff_apply, bernoulliPowerSeries, coeff_mk]
      simp)
  rw [higherOrderBernoulli, h, Polynomial.bernoulli, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 2
  rw [bernoulliPowerSeries, PowerSeries.coeff_mk, ← map_natCast (algebraMap ℚ K), ← map_mul]
  congr 1
  push_cast
  field_simp

/-- Order `0` gives the monomial `Xⁿ`. -/
theorem higherOrderBernoulli_zero (n : ℕ) :
    higherOrderBernoulli K (0 : K) n = Polynomial.X ^ n := by
  rw [higherOrderBernoulli, Finset.sum_eq_single 0] <;>
    simp +contextual [PowerSeries.binomialPow_zero, PowerSeries.coeff_one]

/-- The derivative of a Bernoulli polynomial of order `a` is the Appell derivative
`(Bₙ⁽ᵃ⁾)' = n Bₙ₋₁⁽ᵃ⁾`. -/
theorem derivative_higherOrderBernoulli (a : K) (n : ℕ) :
    Polynomial.derivative (higherOrderBernoulli K a n) =
      (n : Polynomial K) * higherOrderBernoulli K a (n - 1) := by
  cases n with
  | zero => simp [higherOrderBernoulli]
  | succ m =>
    rw [higherOrderBernoulli, higherOrderBernoulli, Polynomial.derivative_sum,
      Finset.sum_range_succ, Finset.mul_sum, Nat.add_sub_cancel]
    simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.derivative_C, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h : (((m + 1).choose k * k.factorial : ℕ) : K) * (((m - k).succ : ℕ) : K) =
        ((m + 1 : ℕ) : K) * ((m.choose k * k.factorial : ℕ) : K) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.succ_sub hk']
      congr 1
      rw [mul_right_comm, ← Nat.choose_mul_succ_eq]
      ring
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.succ_sub hk',
      Nat.succ_sub_one, ← Polynomial.C_eq_natCast, ← mul_assoc, ← mul_assoc,
      ← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 2
    rw [mul_right_comm, h]
    ring

end BernoulliOrder

end TauCeti
