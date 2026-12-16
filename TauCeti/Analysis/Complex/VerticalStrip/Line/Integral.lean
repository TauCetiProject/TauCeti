/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Integrals of powers of the norm along vertical lines

For `a > 1` and `σ ≠ 0` the function `y ↦ ‖σ + iy‖^{-a}` is integrable on `ℝ`, and its integral
is `|σ|^{1-a}` times its value on the line `σ = 1` (for every `σ` and `a`, by the convention for
non-integrable functions). These bounds control integrals
along vertical lines `Re z = σ` of functions with power decay at infinity.

## Main results

* `Complex.norm_add_mul_I_rpow_eq`, `Complex.norm_add_mul_I_abs`,
  `Complex.norm_one_add_mul_I_rpow`: the scaling of `‖σ + iy‖^{-a}` in `σ > 0`, its dependence on
  `σ` through `|σ|` only, and its value `(1 + y²)^{-a/2}` on the line `σ = 1`.
* `Complex.integrable_norm_add_mul_I_rpow_neg`: integrability of `y ↦ ‖σ + iy‖^{-a}`, and
  `Complex.integrable_norm_add_mul_I_rpow_neg_iff`: it holds exactly when `a > 1` and `σ ≠ 0`.
* `Complex.integral_norm_add_mul_I_rpow_neg`: the scaling of its integral in `σ`.

## References

Adapted from B. Braams, `lean-DLMF`, `DLMFMathlib/Analysis/Complex/LaplaceInversion.lean`
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open MeasureTheory Set

namespace Complex

/-- The norm of `σ + iy` for `σ > 0` is `σ` times the norm of `1 + i (y / σ)`. -/
theorem norm_add_mul_I_rpow_eq {σ : ℝ} (hσ : 0 < σ) (a y : ℝ) :
    ‖(σ : ℂ) + y * I‖ ^ (-a) = σ ^ (-a) * ‖(1 : ℂ) + (y / σ : ℝ) * I‖ ^ (-a) := by
  have hz : (σ : ℂ) + y * I = (σ : ℂ) * (1 + (y / σ : ℝ) * I) := by
    push_cast
    field_simp
  rw [hz, norm_mul, norm_real, Real.norm_of_nonneg hσ.le, Real.mul_rpow hσ.le (norm_nonneg _)]

/-- The norm of `σ + iy` depends on `σ` only through `|σ|`. -/
theorem norm_add_mul_I_abs (σ y : ℝ) : ‖(σ : ℂ) + y * I‖ = ‖((|σ| : ℝ) : ℂ) + y * I‖ := by
  rw [norm_add_mul_I, norm_add_mul_I, sq_abs]

/-- On the line `Re z = 1`, the power `‖1 + iy‖^{-a}` is the Japanese bracket
`(1 + ‖y‖²)^{-a/2}`. -/
theorem norm_one_add_mul_I_rpow (a y : ℝ) :
    ‖(1 : ℂ) + y * I‖ ^ (-a) = (1 + ‖y‖ ^ 2) ^ (-a / 2) := by
  rw [← ofReal_one, norm_add_mul_I, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    Real.norm_eq_abs, sq_abs, one_pow]
  ring_nf

/-- The function `y ↦ ‖σ + iy‖^{-a}` is integrable on `ℝ` if and only if `a > 1` and `σ ≠ 0`. -/
theorem integrable_norm_add_mul_I_rpow_neg_iff {a σ : ℝ} :
    (Integrable fun y : ℝ => ‖(σ : ℂ) + y * I‖ ^ (-a)) ↔ 1 < a ∧ σ ≠ 0 := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp only [ne_eq, not_true_eq_false, and_false, iff_false]
    intro h
    exact not_integrableOn_Ioi_rpow (-a) <| h.integrableOn.congr_fun (fun y (hy : 0 < y) => by
      simp [abs_of_pos hy]) measurableSet_Ioi
  have hp := abs_pos.mpr hσ
  simp_rw [norm_add_mul_I_abs σ, norm_add_mul_I_rpow_eq hp]
  rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos hp (-a)).ne') _,
    integrable_comp_div_iff (fun y : ℝ => ‖(1 : ℂ) + y * I‖ ^ (-a)) hp.ne']
  simp_rw [norm_one_add_mul_I_rpow]
  rw [TauCeti.integrable_rpow_neg_one_add_norm_sq_iff]
  simp [hσ]

/-- For `a > 1` and `σ ≠ 0`, the function `y ↦ ‖σ + iy‖^{-a}` is integrable on `ℝ`. -/
theorem integrable_norm_add_mul_I_rpow_neg {a σ : ℝ} (ha : 1 < a) (hσ : σ ≠ 0) :
    Integrable fun y : ℝ => ‖(σ : ℂ) + y * I‖ ^ (-a) :=
  integrable_norm_add_mul_I_rpow_neg_iff.mpr ⟨ha, hσ⟩

/-- The scaling of `∫ ‖σ + iy‖^{-a} dy` for `σ > 0`. -/
private theorem integral_norm_add_mul_I_rpow_neg_of_pos {a σ : ℝ} (hσ : 0 < σ) :
    ∫ y : ℝ, ‖(σ : ℂ) + y * I‖ ^ (-a) = σ ^ (1 - a) * ∫ y : ℝ, ‖(1 : ℂ) + y * I‖ ^ (-a) := by
  have hs := Measure.integral_comp_div (fun y : ℝ => ‖(1 : ℂ) + y * I‖ ^ (-a)) σ
  simp only [abs_of_pos hσ, smul_eq_mul] at hs
  simp only [norm_add_mul_I_rpow_eq hσ, integral_const_mul, hs, ← mul_assoc]
  rw [Real.rpow_sub hσ, Real.rpow_one, Real.rpow_neg hσ.le]
  ring

/-- The integral of `‖σ + iy‖^{-a}` over the line `Re z = σ` is `|σ|^{1-a}` times its integral
over the line `Re z = 1`. For `σ = 0`, and for `a ≤ 1`, both sides are `0`, by the convention for
non-integrable functions. -/
theorem integral_norm_add_mul_I_rpow_neg (a σ : ℝ) :
    ∫ y : ℝ, ‖(σ : ℂ) + y * I‖ ^ (-a) = |σ| ^ (1 - a) * ∫ y : ℝ, ‖(1 : ℂ) + y * I‖ ^ (-a) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · rw [integral_undef fun h => (integrable_norm_add_mul_I_rpow_neg_iff.1 h).2 rfl, abs_zero]
    rcases eq_or_ne a 1 with rfl | ha
    · rw [integral_undef fun h => (integrable_norm_add_mul_I_rpow_neg_iff (σ := 1).1
        (by simpa using h)).1.false, mul_zero]
    · rw [Real.zero_rpow (sub_ne_zero.mpr (Ne.symm ha)), zero_mul]
  · simp only [norm_add_mul_I_abs σ]
    exact integral_norm_add_mul_I_rpow_neg_of_pos (abs_pos.mpr hσ)

end Complex
