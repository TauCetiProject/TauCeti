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
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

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

/-- For `a > 1` the function `y ↦ ‖1 + iy‖^{-a}` is integrable on `ℝ`. -/
private theorem integrable_norm_one_add_mul_I_rpow_neg {a : ℝ} (ha : 1 < a) :
    Integrable fun y : ℝ => ‖(1 : ℂ) + y * I‖ ^ (-a) := by
  simp_rw [norm_one_add_mul_I_rpow]
  exact integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (by simpa using ha)

/-- For `a ≤ 1` the function `y ↦ ‖σ + iy‖^{-a}` is not integrable on `(1, ∞)`: there it is at
least `‖σ + iy‖⁻¹ ≥ ((|σ| + 1) y)⁻¹`. -/
private theorem not_integrableOn_norm_add_mul_I_rpow_neg {a : ℝ} (ha : a ≤ 1) (σ : ℝ) :
    ¬IntegrableOn (fun y : ℝ => ‖(σ : ℂ) + y * I‖ ^ (-a)) (Ioi 1) := by
  intro h
  refine not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) le_rfl ?_
  refine (h.const_mul (|σ| + 1)).mono' (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun y (hy : 1 < y) => ?_)
  have hy0 : 0 < y := zero_lt_one.trans hy
  have h1 : 1 ≤ ‖(σ : ℂ) + y * I‖ := by
    have := abs_im_le_norm ((σ : ℂ) + y * I)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add,
      add_zero, abs_of_pos hy0] at this
    linarith
  have hn : ‖(σ : ℂ) + y * I‖ ≤ (|σ| + 1) * y := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hy0]
    nlinarith [abs_nonneg σ]
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg_one]
  calc y⁻¹ = (|σ| + 1) * ((|σ| + 1) * y)⁻¹ := by field_simp
    _ ≤ (|σ| + 1) * ‖(σ : ℂ) + y * I‖⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (zero_lt_one.trans_le h1) hn) (by positivity)
    _ = (|σ| + 1) * ‖(σ : ℂ) + y * I‖ ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
    _ ≤ (|σ| + 1) * ‖(σ : ℂ) + y * I‖ ^ (-a) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
        (by positivity)

/-- For `a > 1` and `σ ≠ 0`, the function `y ↦ ‖σ + iy‖^{-a}` is integrable on `ℝ`. -/
theorem integrable_norm_add_mul_I_rpow_neg {a σ : ℝ} (ha : 1 < a) (hσ : σ ≠ 0) :
    Integrable fun y : ℝ => ‖(σ : ℂ) + y * I‖ ^ (-a) := by
  simpa only [norm_add_mul_I_abs σ, norm_add_mul_I_rpow_eq (abs_pos.mpr hσ)] using
    ((integrable_norm_one_add_mul_I_rpow_neg ha).comp_div
      (abs_pos.mpr hσ).ne').const_mul (|σ| ^ (-a))

/-- The function `y ↦ ‖σ + iy‖^{-a}` is integrable on `ℝ` if and only if `a > 1` and `σ ≠ 0`. -/
theorem integrable_norm_add_mul_I_rpow_neg_iff {a σ : ℝ} :
    (Integrable fun y : ℝ => ‖(σ : ℂ) + y * I‖ ^ (-a)) ↔ 1 < a ∧ σ ≠ 0 := by
  refine ⟨fun h => ⟨lt_of_not_ge fun ha => not_integrableOn_norm_add_mul_I_rpow_neg ha σ
    h.integrableOn, ?_⟩, fun h => integrable_norm_add_mul_I_rpow_neg h.1 h.2⟩
  rintro rfl
  exact not_integrableOn_Ioi_rpow (-a) <| h.integrableOn.congr_fun (fun y (hy : 0 < y) => by
    simp [abs_of_pos hy]) measurableSet_Ioi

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
