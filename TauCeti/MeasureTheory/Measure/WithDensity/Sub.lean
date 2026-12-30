/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-!
# The excess of one measure with density over another

For two measures with densities `f` and `g` relative to the same measure `μ`, the difference of
their values on a set is at most the integral of the truncated difference `f - g`. No finiteness is
assumed, and the set need not be measurable.

## Main results

* `MeasureTheory.withDensity_apply_sub_le_lintegral`:
  `μ.withDensity f A - μ.withDensity g A ≤ ∫⁻ (f - g) dμ`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞}

/-- On any set, the excess of the measure with density `f` over the measure with density `g` is at
most the integral of the truncated difference `f - g`. Only `g` has to be almost everywhere
measurable. -/
theorem withDensity_apply_sub_le_lintegral (hg : AEMeasurable g μ) (A : Set α) :
    μ.withDensity f A - μ.withDensity g A ≤ ∫⁻ x, f x - g x ∂μ := by
  -- Enlarge `A` to a measurable set of the same mass for the density `g`.
  set B := toMeasurable (μ.withDensity g) A
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  calc μ.withDensity f A - μ.withDensity g A
      ≤ μ.withDensity f B - μ.withDensity g B := by
        rw [measure_toMeasurable]
        exact tsub_le_tsub_right (measure_mono (subset_toMeasurable _ A)) _
    _ ≤ ∫⁻ x in B, f x - g x ∂μ := by
        rw [withDensity_apply f hB, withDensity_apply g hB]
        exact lintegral_sub_le' _ _ hg.restrict
    _ ≤ ∫⁻ x, f x - g x ∂μ := setLIntegral_le_lintegral _ _

end MeasureTheory
