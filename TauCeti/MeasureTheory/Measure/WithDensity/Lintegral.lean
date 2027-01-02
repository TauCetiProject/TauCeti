/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Bounds on integrals with respect to a measure with a density

For an almost everywhere measurable density `f` and an arbitrary function `g`, both with values in
`[0, ∞]`, the integral of `g` with respect to the measure with density `f` is at most the integral
of `f * g`. For the density `f⁻¹`, this is a bound by the integral of the quotient `g / f`, where
`f` may take the values `0` and `∞`.

## Main statements

* `MeasureTheory.lintegral_withDensity_le_lintegral_mul₀`: the integral with respect to the measure
  with density `f` is at most the integral of the product with `f`.
* `MeasureTheory.lintegral_withDensity_inv_le_lintegral_div`: the integral with respect to the
  measure with density `f⁻¹` is at most the integral of the quotient by `f`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f : α → ℝ≥0∞}

/-- The integral of `g` with respect to the measure with density `f` is at most the integral of
`f * g`. The function `g` need not be measurable. This is the version of
`MeasureTheory.lintegral_withDensity_le_lintegral_mul` for an almost everywhere measurable `f`. -/
theorem lintegral_withDensity_le_lintegral_mul₀ (hf : AEMeasurable f μ) (g : α → ℝ≥0∞) :
    ∫⁻ x, g x ∂μ.withDensity f ≤ ∫⁻ x, (f * g) x ∂μ := by
  rw [withDensity_congr_ae hf.ae_eq_mk]
  refine (lintegral_withDensity_le_lintegral_mul μ hf.measurable_mk g).trans_eq ?_
  exact lintegral_congr_ae (hf.ae_eq_mk.symm.mul .rfl)

/-- For an almost everywhere measurable `f`, the integral of `g` with respect to the measure with
density `f⁻¹` is at most the integral of `g / f`. The function `g` need not be measurable. -/
theorem lintegral_withDensity_inv_le_lintegral_div (hf : AEMeasurable f μ) (g : α → ℝ≥0∞) :
    ∫⁻ x, g x ∂μ.withDensity (fun x ↦ (f x)⁻¹) ≤ ∫⁻ x, g x / f x ∂μ := by
  simpa [ENNReal.div_eq_inv_mul] using
    lintegral_withDensity_le_lintegral_mul₀ (f := fun x ↦ (f x)⁻¹) hf.inv g

end MeasureTheory
