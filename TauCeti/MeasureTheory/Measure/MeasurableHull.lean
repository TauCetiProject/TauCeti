/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Module

/-!
# Measurable hulls inside a measurable set

A subset `A` of a measurable set `Ω` lies in a measurable subset of `Ω` of the same measure:
intersect Mathlib's measurable hull `toMeasurable μ A` with `Ω`.

A measurable hull of `A` for a sum `μ + ν` of measures with `(μ + ν) A` finite is a measurable hull
for each summand.

## Main results

* `MeasureTheory.exists_measurableSet_subset_measure_eq`: the measurable hull of `A` inside `Ω`.
* `MeasureTheory.Measure.measure_toMeasurable_add_left`,
  `MeasureTheory.Measure.measure_toMeasurable_add_right`: a measurable hull for `μ + ν` has the
  `μ`-measure and the `ν`-measure of the set.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}

/-- A subset `A` of a measurable set `Ω` lies in a measurable subset of `Ω` of the same measure. -/
theorem exists_measurableSet_subset_measure_eq {A : Set E} (hΩ : MeasurableSet Ω) (hA : A ⊆ Ω) :
    ∃ A', A ⊆ A' ∧ A' ⊆ Ω ∧ MeasurableSet A' ∧ μ A' = μ A :=
  ⟨toMeasurable μ A ∩ Ω, subset_inter (subset_toMeasurable μ A) hA, inter_subset_right,
    (measurableSet_toMeasurable μ A).inter hΩ,
    le_antisymm ((measure_mono inter_subset_left).trans_eq (measure_toMeasurable A))
      (measure_mono (subset_inter (subset_toMeasurable μ A) hA))⟩

namespace Measure

variable {ν : Measure E} {s : Set E}

/-- If `(μ + ν) s` is finite, the measurable hull of `s` for `μ + ν` has the same `μ`-measure as
`s`. -/
theorem measure_toMeasurable_add_left (hs : (μ + ν) s ≠ ∞) :
    μ (toMeasurable (μ + ν) s) = μ s := by
  simpa using measure_toMeasurable_add_inter_left MeasurableSet.univ hs

/-- If `(μ + ν) s` is finite, the measurable hull of `s` for `μ + ν` has the same `ν`-measure as
`s`. -/
theorem measure_toMeasurable_add_right (hs : (μ + ν) s ≠ ∞) :
    ν (toMeasurable (μ + ν) s) = ν s := by
  simpa using measure_toMeasurable_add_inter_right MeasurableSet.univ hs

end Measure

end MeasureTheory
