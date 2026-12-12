/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Inversion on the positive half-line

The substitution `x = y⁻¹` maps `(0, ∞)` onto itself with `|dx/dy| = y⁻²`, so for every
`f : ℝ → ℝ≥0∞`, with no measurability hypothesis,

`∫⁻ y in (0, ∞), f (y⁻¹) = ∫⁻ x in (0, ∞), x⁻² f x`.

The proof is the one-variable change of variables
`MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul` for `y ↦ y⁻¹`.

## Main results

* `MeasureTheory.setLIntegral_Ioi_comp_inv`: `∫⁻ y in Ioi 0, f y⁻¹ = ∫⁻ x in Ioi 0, x⁻² f x`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- **Inversion on the positive half-line.** For every `f : ℝ → ℝ≥0∞`,
`∫⁻ y in (0, ∞), f (y⁻¹) = ∫⁻ x in (0, ∞), x⁻² f x`. -/
theorem setLIntegral_Ioi_comp_inv (f : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioi 0, f y⁻¹ = ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ 2)⁻¹ * f x := by
  have himg : (fun x : ℝ ↦ x⁻¹) '' Ioi 0 = Ioi 0 := by
    ext y
    simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ inv_pos.2 hx, fun hy ↦ ⟨y⁻¹, inv_pos.2 hy, inv_inv y⟩⟩
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(x ^ 2)⁻¹) (Ioi 0) x :=
    fun x hx ↦ (hasDerivAt_inv (ne_of_gt hx)).hasDerivWithinAt
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ)))
    hderiv (fun x _ y _ h ↦ inv_injective h) fun y ↦ f y⁻¹
  rw [himg] at hcv
  rw [hcv]
  refine setLIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun x _ ↦ ?_
  simp only [inv_inv, abs_neg, abs_inv, abs_sq x]

end MeasureTheory
