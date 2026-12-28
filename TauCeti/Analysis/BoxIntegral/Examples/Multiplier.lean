/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Examples.GaugeFTC
import TauCeti.Analysis.BoxIntegral.Oriented.Lebesgue
import TauCeti.Analysis.BoxIntegral.Oriented.Multiplier

/-!
# A bounded function that is not a multiplier

Functions of bounded variation are multipliers for the Henstock–Kurzweil integral
(`TauCeti.BoxIntegral.HenstockIntervalIntegrable.mul_of_boundedVariationOn`). Bounded measurable
functions are not in general: if `f` is the derivative of `t² sin(t⁻²)` on `[0, 1]`, the product of
`f` with the indicator function of `{f > 0}` is the positive part of `f`. It is not
Henstock–Kurzweil integrable, since otherwise the positive and negative parts of `f`, and hence
`f`, would be Lebesgue integrable. In particular that indicator function has unbounded variation.
-/

public section

open MeasureTheory Set

namespace TauCeti.BoxIntegral.Examples

/-- The derivative `f` of `t² sin(t⁻²)` is Henstock–Kurzweil integrable on `[0, 1]`, but its product
with the indicator function of `{f > 0}` is not. -/
theorem not_henstockIntervalIntegrable_deriv_oscillatoryPrimitive_mul_indicator :
    ¬HenstockIntervalIntegrable (fun t ↦ deriv oscillatoryPrimitive t *
      {x | 0 < deriv oscillatoryPrimitive x}.indicator 1 t) 0 1 := by
  intro h
  have hf := hasHenstockIntervalIntegral_deriv_oscillatoryPrimitive.henstockIntervalIntegrable
  -- a nonnegative Henstock–Kurzweil integrable function is Lebesgue integrable
  have hnonneg {k : ℝ → ℝ} (hk : HenstockIntervalIntegrable k 0 1) (h0 : ∀ t, 0 ≤ k t) :
      IntegrableOn k (uIcc 0 1) :=
    hk.integrableOn_of_ae_le integrableOn_zero (.of_forall fun t _ ↦ h0 t)
  have hpos := hnonneg h fun t ↦ by
    by_cases ht : 0 < deriv oscillatoryPrimitive t <;> simp [ht, le_of_lt]
  have hneg := hnonneg (h.sub hf) fun t ↦ by
    by_cases ht : 0 < deriv oscillatoryPrimitive t <;> simp [ht, le_of_not_gt]
  refine not_intervalIntegrable_deriv_oscillatoryPrimitive
    (IntegrableOn.intervalIntegrable ((hpos.sub hneg).congr (.of_forall fun t ↦ ?_)))
  simp

/-- The indicator function of the set where the derivative of `t² sin(t⁻²)` is positive has
unbounded variation on `[0, 1]`: otherwise it would be a multiplier for the Henstock–Kurzweil
integral. -/
theorem not_boundedVariationOn_indicator_deriv_oscillatoryPrimitive_pos :
    ¬BoundedVariationOn ({x | 0 < deriv oscillatoryPrimitive x}.indicator (1 : ℝ → ℝ))
      (uIcc 0 1) := fun h ↦
  not_henstockIntervalIntegrable_deriv_oscillatoryPrimitive_mul_indicator
    (hasHenstockIntervalIntegral_deriv_oscillatoryPrimitive.henstockIntervalIntegrable
      |>.mul_of_boundedVariationOn h)

end TauCeti.BoxIntegral.Examples
