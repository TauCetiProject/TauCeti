/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The integral of `√(R² - t²)`

For `0 ≤ R` the function `t ↦ √(R² - t²)` is the height of the half-disc of radius `R` over
`[-R, R]`, and `0` outside that interval, since the square root of a negative number is `0`. Its
antiderivative `(t √(R² - t²) + R² arcsin (t / R)) / 2` is constant on `(-∞, -R]` and on `[R, ∞)`,
so the closed forms here hold for all real endpoints.

## Main results

* `TauCeti.integral_sqrt_const_sq_sub_sq`: the integral between any two real numbers.
* `TauCeti.integral_sqrt_const_sq_sub_sq_right`: the integral from `a` to `R`, which is
  `(R² arccos (a / R) - a √(R² - a²)) / 2`.
* `TauCeti.setLIntegral_Ioi_two_mul_sqrt`: the integral of the chord lengths above a given height.
-/

public section

open Real Set MeasureTheory

namespace TauCeti

variable {R : ℝ}

/-- **The integral of `√(R² - t²)`** between any two real numbers, for `0 ≤ R`. -/
theorem integral_sqrt_const_sq_sub_sq (hR : 0 ≤ R) (a b : ℝ) :
    ∫ t in a..b, √(R ^ 2 - t ^ 2) =
      (b * √(R ^ 2 - b ^ 2) + R ^ 2 * arcsin (b / R)) / 2 -
        (a * √(R ^ 2 - a ^ 2) + R ^ 2 * arcsin (a / R)) / 2 := by
  rcases hR.eq_or_lt with rfl | hR
  · simp [sqrt_eq_zero_of_nonpos, sq_nonneg]
  have hi : Continuous fun t : ℝ ↦ √(R ^ 2 - t ^ 2) := by fun_prop
  refine integral_eq_of_hasDerivAt_off_countable
    (fun t ↦ (t * √(R ^ 2 - t ^ 2) + R ^ 2 * arcsin (t / R)) / 2) _
    ((countable_singleton (-R)).insert R) (by fun_prop) (fun t ht ↦ ?_) (hi.intervalIntegrable _ _)
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at ht
  -- The antiderivative is differentiated away from `t = ± R`, where the square root is not
  -- differentiable.
  have hne : R ^ 2 - t ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (fun h ↦ ht.2.2 (by linarith)) (sub_ne_zero.2 (Ne.symm ht.2.1))
  have hs : HasDerivAt (fun t ↦ √(R ^ 2 - t ^ 2)) (-(2 * t) / (2 * √(R ^ 2 - t ^ 2))) t := by
    simpa using ((hasDerivAt_pow 2 t).const_sub (R ^ 2)).sqrt hne
  have ha : HasDerivAt (fun t ↦ arcsin (t / R)) (1 / √(R ^ 2 - t ^ 2)) t := by
    have h := (hasDerivAt_arcsin (x := t / R)
      (by rw [Ne, div_eq_iff hR.ne', neg_one_mul]; exact ht.2.2)
      (by rw [Ne, div_eq_one_iff_eq hR.ne']; exact ht.2.1)).comp t ((hasDerivAt_id t).div_const R)
    have hq : 1 - (t / R) ^ 2 = (R ^ 2 - t ^ 2) / R ^ 2 := by field_simp
    refine h.congr_deriv ?_
    rw [hq, sqrt_div' _ (sq_nonneg R), sqrt_sq hR.le]
    field_simp
  refine ((((hasDerivAt_id t).mul hs).add (ha.const_mul (R ^ 2))).div_const 2).congr_deriv ?_
  -- With `s = √(R² - t²)` the sum is `(s + (R² - t²) / s) / 2`, and `(R² - t²) / s = s`.
  simp only [id_eq]
  linear_combination (1 / 2 : ℝ) * div_sqrt (x := R ^ 2 - t ^ 2)

/-- **The integral of `√(R² - t²)` up to the radius.** For `0 ≤ R` and every real `a`,
`∫ₐᴿ √(R² - t²) dt = (R² arccos (a / R) - a √(R² - a²)) / 2`. For `a ≥ R` both sides are `0`. -/
theorem integral_sqrt_const_sq_sub_sq_right (hR : 0 ≤ R) (a : ℝ) :
    ∫ t in a..R, √(R ^ 2 - t ^ 2) =
      (R ^ 2 * arccos (a / R) - a * √(R ^ 2 - a ^ 2)) / 2 := by
  rw [integral_sqrt_const_sq_sub_sq hR]
  rcases hR.eq_or_lt with rfl | hR
  · simp [sqrt_eq_zero_of_nonpos, sq_nonneg]
  rw [div_self hR.ne', arcsin_one, sub_self, sqrt_zero, arccos_eq_pi_div_two_sub_arcsin]
  ring

/-- The integral of the chord lengths of a disc of radius `R ≥ 0` over the heights above `t`. -/
theorem setLIntegral_Ioi_two_mul_sqrt (hR : 0 ≤ R) (t : ℝ) :
    ∫⁻ s in Ioi t, ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2)) =
      ENNReal.ofReal (R ^ 2 * arccos (t / R) - t * √(R ^ 2 - t ^ 2)) := by
  have hzero {s : ℝ} (hs : R ≤ s) : √(R ^ 2 - s ^ 2) = 0 :=
    sqrt_eq_zero_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ hR hs 2))
  have hint : ∫⁻ s in Ioi t, ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2)) =
      ∫⁻ s in Ioc t R, ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    congr 1 with s
    by_cases hs : s ≤ R
    · simp [indicator_apply, hs]
    · simp [indicator_apply, hs, hzero (not_le.1 hs).le]
  have hval := integral_sqrt_const_sq_sub_sq_right hR t
  rw [hint]
  rcases le_total t R with ht | ht
  · rw [← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun s : ℝ ↦ 2 * √(R ^ 2 - s ^ 2)).integrableOn_Ioc)
      (ae_of_all _ fun s ↦ by positivity), ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_const_mul, hval, mul_div_cancel₀ _ two_ne_zero]
  · rw [Ioc_eq_empty ht.not_gt, setLIntegral_empty, hzero ht, mul_zero, sub_zero]
    rcases hR.eq_or_lt with rfl | hR
    · simp
    · simp [arccos_eq_zero.2 ((one_le_div hR).2 ht)]

end TauCeti
