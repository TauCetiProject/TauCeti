/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# A common measurable superset with the same restrictions

For one s-finite measure `μ`, the measurable hull `toMeasurable μ s` of a set `s` satisfies
`μ.restrict (toMeasurable μ s) = μ.restrict s`. This file gives one measurable superset of `s` with
this property for countably many measures. Mathlib's `exists_measurable_superset_forall_eq` compares
only the measures of the two sets, for arbitrary measures.

## Main results

* `MeasureTheory.exists_measurable_superset_forall_restrict_eq`: countably many s-finite measures
  have the same restrictions to a set and to a common measurable superset.
-/

public section

open Set

namespace MeasureTheory

/-- For countably many s-finite measures `μ i`, every set `s`, measurable or not, has a measurable
superset `t` such that all the restrictions of the `μ i` to `t` and to `s` agree. -/
theorem exists_measurable_superset_forall_restrict_eq {α ι : Type*} {mα : MeasurableSpace α}
    [Countable ι] (μ : ι → Measure α) [∀ i, SFinite (μ i)] (s : Set α) :
    ∃ t, s ⊆ t ∧ MeasurableSet t ∧ ∀ i, (μ i).restrict t = (μ i).restrict s := by
  have hst : s ⊆ ⋂ i, toMeasurable (μ i) s := subset_iInter fun i ↦ subset_toMeasurable _ _
  refine ⟨_, hst, .iInter fun i ↦ measurableSet_toMeasurable _ _, fun i ↦
    le_antisymm ?_ (Measure.restrict_mono_set _ hst)⟩
  exact (Measure.restrict_mono_set _ (iInter_subset _ i)).trans_eq
    (Measure.restrict_toMeasurable_of_sfinite s)

end MeasureTheory
