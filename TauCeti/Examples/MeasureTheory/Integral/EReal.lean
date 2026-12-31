/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Integral.EReal.Linear
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow

/-!
# The extended-real integral of `x⁻¹` on `(-1, 1)`

The function `x ↦ x⁻¹` is odd, but its extended-real integral `MeasureTheory.erealIntegral` over
`(-1, 1)` is `⊥`, not `0`: both its positive and its negative part have integral `∞`. So it is not
`MeasureTheory.EIntegrable`, although it is measurable and finite everywhere.

The same function shows that `MeasureTheory.erealIntegral_add` needs one of the two functions to be
`EIntegrable`. The integrals of `x⁻¹` and of `-x⁻¹` are both `⊥`, so they are not opposite
infinities, but the integral of the sum, which is `0` everywhere, is `0` and not `⊥ + ⊥ = ⊥`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Examples.ERealIntegral

/-- The positive part of `x⁻¹` has infinite integral over `(-1, 1)`. -/
theorem lintegral_ofReal_inv_Ioo : ∫⁻ x in Ioo (-1 : ℝ) 1, ENNReal.ofReal x⁻¹ = ∞ := by
  have h : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal x⁻¹ = ∞ := by
    simpa using lintegral_Ioo_inv_pow_eq_top le_rfl one_pos
  exact top_unique (h.symm.trans_le (lintegral_mono_set (Ioo_subset_Ioo_left (by norm_num))))

/-- The negative part of `x⁻¹` has infinite integral over `(-1, 1)`. -/
theorem lintegral_ofReal_neg_inv_Ioo : ∫⁻ x in Ioo (-1 : ℝ) 1, ENNReal.ofReal (-x⁻¹) = ∞ := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x ↦ ENNReal.ofReal x⁻¹) (Ioo (-1) 1)
  simpa [inv_neg, lintegral_ofReal_inv_Ioo] using h

/-- The integral of `x⁻¹` over `(-1, 1)` is `⊥`, although the function is odd. -/
theorem erealIntegral_inv_Ioo :
    erealIntegral (volume.restrict (Ioo (-1 : ℝ) 1)) (fun x ↦ ((x⁻¹ : ℝ) : EReal)) = ⊥ := by
  simpa [erealIntegral_eq_bot_iff, ← EReal.coe_neg] using lintegral_ofReal_neg_inv_Ioo

/-- The integral of `-x⁻¹` over `(-1, 1)` is `⊥` as well. -/
theorem erealIntegral_neg_inv_Ioo :
    erealIntegral (volume.restrict (Ioo (-1 : ℝ) 1)) (fun x ↦ ((-x⁻¹ : ℝ) : EReal)) = ⊥ := by
  simpa [erealIntegral_eq_bot_iff, ← EReal.coe_neg] using lintegral_ofReal_inv_Ioo

/-- The function `x⁻¹` is not `EIntegrable` on `(-1, 1)`. -/
theorem not_eintegrable_inv_Ioo :
    ¬ EIntegrable (fun x : ℝ ↦ ((x⁻¹ : ℝ) : EReal)) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  intro h
  simpa [← EReal.coe_neg, lintegral_ofReal_inv_Ioo, lintegral_ofReal_neg_inv_Ioo] using
    h.lintegral_ne_top_or

/-- The integral is not additive for `x⁻¹` and `-x⁻¹` on `(-1, 1)`, neither of which is
`EIntegrable`. -/
theorem erealIntegral_inv_add_neg_inv_ne :
    erealIntegral (volume.restrict (Ioo (-1 : ℝ) 1))
        (fun x ↦ ((x⁻¹ : ℝ) : EReal) + ((-x⁻¹ : ℝ) : EReal)) ≠
      erealIntegral (volume.restrict (Ioo (-1 : ℝ) 1)) (fun x ↦ ((x⁻¹ : ℝ) : EReal)) +
        erealIntegral (volume.restrict (Ioo (-1 : ℝ) 1)) (fun x ↦ ((-x⁻¹ : ℝ) : EReal)) := by
  rw [erealIntegral_inv_Ioo, erealIntegral_neg_inv_Ioo]
  simp only [← EReal.coe_add, add_neg_cancel]
  simp

end TauCeti.Examples.ERealIntegral
