/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Complex.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Sqrt.Sector
import TauCeti.Analysis.SpecialFunctions.Complex.Log.AddSqrt

/-!
# The integral of `z cos θ / (1 + z² cos² θ)` over a quarter period

With the principal square root and logarithm,
`∫₀^{π/2} z cos θ / (1 + z² cos² θ) dθ = log (z + √(1 + z²)) / √(1 + z²)`
whenever `1 + z²` lies in the slit plane, that is, for `z` off the two rays `± i [1, ∞)`. The
numerator on the right is the principal inverse hyperbolic sine of `z`.

## Main results

* `Complex.integral_mul_cos_div_one_add_sq_mul_cos_sq`: the evaluation above.
* `Complex.integral_mul_cos_div_sq_add_mul_cos_sq`: the scaled integral for `|Im b| < Re a`.
-/

public section

open Set
open scoped Real

namespace Complex

/-- For `1 + z²` in the slit plane, with principal square root and logarithm,
`∫₀^{π/2} z cos θ / (1 + z² cos² θ) dθ = log (z + √(1 + z²)) / √(1 + z²)`. -/
theorem integral_mul_cos_div_one_add_sq_mul_cos_sq {z : ℂ} (hz : 1 + z ^ 2 ∈ slitPlane) :
    ∫ θ in (0 : ℝ)..π / 2, z * Real.cos θ / (1 + z ^ 2 * Real.cos θ ^ 2) =
      log (z + sqrt (1 + z ^ 2)) / sqrt (1 + z ^ 2) := by
  have hs2 := sq_sqrt (1 + z ^ 2)
  have hp := add_sqrt_one_add_sq_re_pos hz
  have hs0 : sqrt (1 + z ^ 2) ≠ 0 := sqrt_eq_zero_iff.not.2 (slitPlane_ne_zero hz)
  -- `√(1 + z²) ± z sin θ` have positive real part, and their product is `1 + z² cos² θ`
  have hsin (θ : ℝ) : 0 < (z * Real.sin θ + sqrt (1 + z ^ 2)).re :=
    mul_ofReal_add_sqrt_one_add_sq_re_pos hz (Real.abs_sin_le_one θ)
  have hsin' (θ : ℝ) : 0 < (sqrt (1 + z ^ 2) - z * Real.sin θ).re := by
    simpa [sub_eq_neg_add] using hsin (-θ)
  simp only [add_comm (z * _)] at hsin
  set s := sqrt (1 + z ^ 2)
  have hprod (θ : ℝ) :
      1 + z ^ 2 * Real.cos θ ^ 2 = (s + z * Real.sin θ) * (s - z * Real.sin θ) := by
    have h : (Real.sin θ : ℂ) ^ 2 + Real.cos θ ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    linear_combination -hs2 + z ^ 2 * h
  have hderiv (θ : ℝ) : HasDerivAt
      (fun θ : ℝ ↦ (log (s + z * Real.sin θ) - log (s - z * Real.sin θ)) / (2 * s))
      (z * Real.cos θ / (1 + z ^ 2 * Real.cos θ ^ 2)) θ := by
    have h := (Real.hasDerivAt_sin θ).ofReal_comp.const_mul z
    have hd := (((h.const_add s).clog_real (.inl (hsin θ))).sub
      ((h.const_sub s).clog_real (.inl (hsin' θ)))).div_const (2 * s)
    refine hd.congr_deriv ?_
    have h₁ := ne_zero_of_re_pos (hsin θ)
    have h₂ := ne_zero_of_re_pos (hsin' θ)
    rw [hprod]
    field_simp
    ring
  have hcont : Continuous fun θ : ℝ ↦ z * Real.cos θ / (1 + z ^ 2 * Real.cos θ ^ 2) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ z * (Real.cos θ : ℂ)).div (by fun_prop) fun θ ↦ by
      rw [hprod]
      exact mul_ne_zero (ne_zero_of_re_pos (hsin θ)) (ne_zero_of_re_pos (hsin' θ))
  -- `s - z` is the inverse of `s + z`, so its logarithm is the negative
  have hinv : s - z = (z + s)⁻¹ := eq_inv_of_mul_eq_one_right (by linear_combination hs2)
  have hlog : log (s - z) = -log (z + s) := by
    rw [hinv, log_inv _ (slitPlane_arg_ne_pi (.inl hp))]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
    (hcont.intervalIntegrable _ _)]
  simp only [Real.sin_pi_div_two, Real.sin_zero, ofReal_one, ofReal_zero, mul_one, mul_zero,
    sub_zero, add_zero, sub_self, zero_div]
  rw [hlog, add_comm s z]
  field_simp
  ring

/-- For `|Im b| < Re a`,
`∫₀^{π/2} b cos θ / (a² + b² cos² θ) dθ = log ((b + √(a² + b²))/a) / √(a² + b²)`. -/
theorem integral_mul_cos_div_sq_add_mul_cos_sq {a b : ℂ} (h : |b.im| < a.re) :
    ∫ θ in (0 : ℝ)..π / 2, b * Real.cos θ / (a ^ 2 + (b * Real.cos θ) ^ 2) =
      log ((b + sqrt (a ^ 2 + b ^ 2)) / a) / sqrt (a ^ 2 + b ^ 2) := by
  have ha0 : a ≠ 0 := ne_zero_of_re_pos ((abs_nonneg _).trans_lt h)
  have hsq := sqrt_one_add_div_sq h
  have hslit : 1 + (b / a) ^ 2 ∈ slitPlane :=
    (sqrt_re_pos_iff _).1 (hsq ▸ sqrt_sq_add_sq_div_re_pos h)
  calc ∫ θ in (0 : ℝ)..π / 2, b * Real.cos θ / (a ^ 2 + (b * Real.cos θ) ^ 2)
      = (∫ θ in (0 : ℝ)..π / 2, b / a * Real.cos θ / (1 + (b / a) ^ 2 * Real.cos θ ^ 2)) / a := by
        rw [← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        field_simp
    _ = _ := by
        rw [integral_mul_cos_div_one_add_sq_mul_cos_sq hslit, hsq, ← add_div]
        field_simp

end Complex
