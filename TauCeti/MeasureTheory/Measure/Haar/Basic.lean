/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# The Haar probability measure of a compact group

On a compact group `G`, the whole group is a positive compact set, and Mathlib's Haar measure
`haarMeasure K₀` gives `K₀` measure `1`. Normalising on `K₀ = ⊤` therefore gives a probability
measure, recorded here as an instance, with its additive version.

## Main results

* `MeasureTheory.Measure.isProbabilityMeasure_haarMeasure_top`: the Haar measure of a compact
  group normalised on the whole group is a probability measure. The additive version is
  `MeasureTheory.Measure.isProbabilityMeasure_addHaarMeasure_top`.
-/

public section

namespace MeasureTheory.Measure

/-- The Haar measure of a compact group normalised on the whole group is a probability
measure. -/
@[to_additive /-- The additive Haar measure of a compact additive group normalised on the whole
group is a probability measure. -/]
instance isProbabilityMeasure_haarMeasure_top {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    IsProbabilityMeasure (haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)) :=
  ⟨by simpa using haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩

end MeasureTheory.Measure
