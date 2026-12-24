/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Weighted measures on sets of finite measure

The formula for a weighted measure on an arbitrary set holds when the set has finite
reference measure, even if the reference measure is not s-finite.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- On a set of finite reference measure, the weighted measure equals the lower integral
of the density, without a measurability assumption on the set. -/
theorem withDensity_apply_of_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ≥0∞) {s : Set α} (hs : μ s ≠ ∞) :
    μ.withDensity f s = ∫⁻ a in s, f a ∂μ := by
  refine le_antisymm ((measure_mono (subset_toMeasurable μ s)).trans ?_) (withDensity_apply_le f s)
  rw [withDensity_apply _ (measurableSet_toMeasurable μ s), Measure.restrict_toMeasurable hs]

/-- Weighting commutes with restriction to any set of finite reference measure. -/
theorem restrict_withDensity_of_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ≥0∞) {s : Set α} (hs : μ s ≠ ∞) :
    (μ.withDensity f).restrict s = (μ.restrict s).withDensity f := by
  ext t ht
  rw [Measure.restrict_apply ht, withDensity_apply _ ht, Measure.restrict_restrict ht,
    withDensity_apply_of_ne_top _ (ne_top_of_le_ne_top hs (measure_mono Set.inter_subset_right))]

end MeasureTheory
