/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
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

* `TauCeti.hasDerivAt_mul_sqrt_one_sub_sq_add_arcsin_div_two`: the derivative of the normalized
  primitive `(t √(1 - t²) + arcsin t) / 2` is `√(1 - t²)` away from `t = ±1`.
* `TauCeti.integral_sqrt_const_sq_sub_sq`: the integral between any two real numbers.
* `TauCeti.integral_sqrt_const_sq_sub_sq_right`: the integral from `a` to `R`, which is
  `(R² arccos (a / R) - a √(R² - a²)) / 2`.
* `TauCeti.setLIntegral_Ioi_two_mul_sqrt`: the integral of the chord lengths above a given height.
-/

public section

open Real Set MeasureTheory

namespace TauCeti

variable {R : ℝ}

/-- Away from `x = ±1`, the normalized semicircle primitive `(t √(1 - t²) + arcsin t) / 2` has
derivative `√(1 - x²)`, including outside the unit interval where the derivative vanishes. -/
theorem hasDerivAt_mul_sqrt_one_sub_sq_add_arcsin_div_two {x : ℝ} (hm : x ≠ -1)
    (hp : x ≠ 1) :
    HasDerivAt (fun t ↦ (t * √(1 - t ^ 2) + arcsin t) / 2) (√(1 - x ^ 2)) x := by
  have hne : 1 - x ^ 2 ≠ 0 := by
    rw [← one_pow 2, sq_sub_sq]
    exact mul_ne_zero (fun h ↦ hm (by linarith)) (sub_ne_zero.2 hp.symm)
  have hs : HasDerivAt (fun t ↦ √(1 - t ^ 2)) (-(2 * x) / (2 * √(1 - x ^ 2))) x := by
    simpa using ((hasDerivAt_pow 2 x).const_sub 1).sqrt hne
  refine ((((hasDerivAt_id x).mul hs).add (hasDerivAt_arcsin hm hp)).div_const 2).congr_deriv ?_
  simp only [id_eq]
  linear_combination (1 / 2 : ℝ) * div_sqrt (x := 1 - x ^ 2)

/-- **The integral of `√(R² - t²)`** for arbitrary real endpoints and radius parameter. -/
theorem integral_sqrt_const_sq_sub_sq (R a b : ℝ) :
    ∫ t in a..b, √(R ^ 2 - t ^ 2) =
      (b * √(R ^ 2 - b ^ 2) + R ^ 2 * arcsin (b / |R|)) / 2 -
        (a * √(R ^ 2 - a ^ 2) + R ^ 2 * arcsin (a / |R|)) / 2 := by
  by_cases h : R = 0
  · simp [h, sqrt_eq_zero_of_nonpos, sq_nonneg]
  have hr := abs_pos.mpr h
  have hs (t : ℝ) : √(1 - (t / |R|) ^ 2) = √(R ^ 2 - t ^ 2) / |R| := by
    have hq : 1 - (t / |R|) ^ 2 = (R ^ 2 - t ^ 2) / |R| ^ 2 := by
      rw [div_pow, sq_abs]
      field_simp
    rw [hq, sqrt_div' _ (sq_nonneg _), sqrt_sq hr.le]
  have hi : Continuous fun t : ℝ ↦ √(R ^ 2 - t ^ 2) := by fun_prop
  refine integral_eq_of_hasDerivAt_off_countable
    (fun t ↦ (t * √(R ^ 2 - t ^ 2) + R ^ 2 * arcsin (t / |R|)) / 2) _
    ((countable_singleton (-|R|)).insert |R|) (by fun_prop) (fun t ht ↦ ?_)
    (hi.intervalIntegrable _ _)
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at ht
  have hd := hasDerivAt_mul_sqrt_one_sub_sq_add_arcsin_div_two (x := t / |R|)
    (by rw [Ne, div_eq_iff hr.ne', neg_one_mul]; exact ht.2.2)
    (by rw [Ne, div_eq_one_iff_eq hr.ne']; exact ht.2.1)
  convert (hd.comp t ((hasDerivAt_id t).div_const |R|)).const_mul (R ^ 2) using 1
  · ext u
    simp only [Function.comp_apply, id_eq, hs]
    rw [← sq_abs R]
    field_simp
  · rw [hs, ← sq_abs R]
    field_simp

/-- **The integral of `√(R² - t²)` up to the radius.** For `0 ≤ R` and every real `a`,
`∫ₐᴿ √(R² - t²) dt = (R² arccos (a / R) - a √(R² - a²)) / 2`. For `a ≥ R` both sides are `0`. -/
theorem integral_sqrt_const_sq_sub_sq_right (hR : 0 ≤ R) (a : ℝ) :
    ∫ t in a..R, √(R ^ 2 - t ^ 2) =
      (R ^ 2 * arccos (a / R) - a * √(R ^ 2 - a ^ 2)) / 2 := by
  rw [integral_sqrt_const_sq_sub_sq, abs_of_nonneg hR]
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
    have hsupp : Function.support (fun s : ℝ ↦ ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2))) ⊆
        Iic R := by
      intro s hs
      exact le_of_not_gt fun h ↦ hs (by simp [hzero h.le])
    rw [← setLIntegral_eq_of_support_subset (μ := volume.restrict (Ioi t)) hsupp,
      Measure.restrict_restrict' measurableSet_Ioi, inter_comm, Ioi_inter_Iic]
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
