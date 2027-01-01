/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Integrals of functions of `a⁻¹ + a c` over the half-line

For `c > 0` the substitution `w = (a c - a⁻¹) / 2` maps `(0, ∞)` bijectively to `ℝ`, and
`c + w² = ((a⁻¹ + a c) / 2)²`. It turns the integral of `h ((a⁻¹ + a c) / 2)` for the measure
`da / a` into an integral of a function of `√(c + w²)` over the line.

## Main results

* `TauCeti.lintegral_Ioi_inv_mul_comp_inv_add_mul`: this substitution, for lower integrals.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal

namespace TauCeti

/-- The substitution `w = (a c - a⁻¹) / 2` in the integral over `(0, ∞)` of a function of
`(a⁻¹ + a c) / 2`, which is `√(c + w²)`, for the measure `da / a`. -/
theorem lintegral_Ioi_inv_mul_comp_inv_add_mul {h : ℝ → ℝ≥0∞} {c : ℝ} (hc : 0 < c) :
    ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * h ((a⁻¹ + a * c) / 2) =
      ∫⁻ w, ENNReal.ofReal (√(c + w ^ 2))⁻¹ * h √(c + w ^ 2) := by
  let φ (a : ℝ) : ℝ := (a * c - a⁻¹) / 2
  have hφ' (a : ℝ) (ha : a ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt φ ((c + (a ^ 2)⁻¹) / 2) (Ioi 0) a := by
    have := (((hasDerivAt_id a).mul_const c).sub (hasDerivAt_inv (ne_of_gt ha))).div_const 2
    exact (this.congr_deriv (by ring)).hasDerivWithinAt
  have hsqrt (a : ℝ) (ha : 0 < a) : √(c + φ a ^ 2) = (a⁻¹ + a * c) / 2 := by
    rw [show c + φ a ^ 2 = ((a⁻¹ + a * c) / 2) ^ 2 by simp only [φ]; field_simp; ring]
    exact sqrt_sq (by positivity)
  have hinj : InjOn φ (Ioi 0) := by
    intro a ha b hb hab
    have h1 := hsqrt a ha
    rw [hab, hsqrt b hb] at h1
    simp only [φ] at hab
    exact mul_right_cancel₀ hc.ne' (by linarith)
  have hsurj : φ '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun w ↦ ⟨(w + √(c + w ^ 2)) / c, ?_, ?_⟩
    · have : |w| < √(c + w ^ 2) := by
        rw [← sqrt_sq_eq_abs]; exact sqrt_lt_sqrt (sq_nonneg w) (by linarith)
      have := neg_abs_le w
      have h4 : 0 < w + √(c + w ^ 2) := by linarith
      exact div_pos h4 hc
    · have h2 : √(c + w ^ 2) ^ 2 = c + w ^ 2 := sq_sqrt (by positivity)
      have h3 : w + √(c + w ^ 2) ≠ 0 := fun h ↦ by
        have h4 : √(c + w ^ 2) = -w := by linarith
        rw [h4] at h2
        linarith
      simp only [φ]
      field_simp
      linear_combination h2
  rw [← setLIntegral_univ (μ := volume) fun w ↦ ENNReal.ofReal (√(c + w ^ 2))⁻¹ * h √(c + w ^ 2),
    ← hsurj,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hφ' hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) ↦ ?_
  rw [hsqrt a ha, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity)]
  congr 2
  field_simp
  ring

end TauCeti
