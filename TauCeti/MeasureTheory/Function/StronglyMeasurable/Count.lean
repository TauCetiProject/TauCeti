/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Strong measurability for the counting measure

Only the empty set is null for the counting measure, so almost-everywhere strong measurability is
strong measurability (`MeasureTheory.aestronglyMeasurable_count_iff`). On a discrete measurable
space every function is measurable, so for a pseudo-metrizable codomain this is separability of the
range (`MeasureTheory.aestronglyMeasurable_count_iff_isSeparable_range`).

## Main results

* `MeasureTheory.aestronglyMeasurable_count_iff`: for the counting measure, a.e. strong
  measurability is strong measurability.
* `MeasureTheory.aestronglyMeasurable_count_iff_isSeparable_range`: on a discrete measurable space
  and for a pseudo-metrizable codomain, it is separability of the range.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I, Springer,
  2016, Section 1.1 (strong measurability and separable range).
-/

public section

open Set TopologicalSpace

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [TopologicalSpace β] {f : α → β}

/-- Only the empty set is null for the counting measure, so a function is a.e. strongly measurable
for it exactly when it is strongly measurable. No measurability of singletons is needed. -/
@[simp]
theorem aestronglyMeasurable_count_iff :
    AEStronglyMeasurable f Measure.count ↔ StronglyMeasurable f := by
  refine ⟨fun ⟨g, hg, hfg⟩ ↦ ?_, fun hf ↦ hf.aestronglyMeasurable⟩
  obtain rfl : f = g := funext (Measure.ae_count_iff.1 hfg)
  exact hg

/-- On a discrete measurable space, a function into a pseudo-metrizable space is a.e. strongly
measurable for the counting measure exactly when its range is separable. -/
theorem aestronglyMeasurable_count_iff_isSeparable_range [DiscreteMeasurableSpace α]
    [PseudoMetrizableSpace β] :
    AEStronglyMeasurable f Measure.count ↔ IsSeparable (range f) := by
  borelize β
  rw [aestronglyMeasurable_count_iff, stronglyMeasurable_iff_measurable_separable]
  exact and_iff_right .of_discrete

end MeasureTheory
