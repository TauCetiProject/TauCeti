/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Prod

/-!
# The closed range of a sequence depends measurably on the sequence

For countably many points `x i` of a second-countable space whose open sets are measurable, the set
of pairs `(x, y)` such that `y` lies in the closure of `{x i}` is measurable. For a continuous path
in a Hausdorff space, on a compact time interval and sampled at a dense sequence of times, this
closure is the range of the path (`DenseRange.closure_range_comp`). So the lemmas make events and
volumes that involve the range of such a random path measurable.

## Main results

* `TauCeti.MeasureTheory.measurableSet_mem_closure_range`: the pairs `(x, y)` with `y` in the closed
  range of `x` form a measurable set.
* `TauCeti.MeasureTheory.measurableSet_setOf_mem_closure_range`: so do the families `x` whose closed
  range contains a given point `y`, in a first-countable space.
* `TauCeti.MeasureTheory.measurable_measure_closure_range`: for an s-finite measure on the space,
  the measure of the closed range is a measurable function of the family.
* `TauCeti.MeasureTheory.measurable_measure_mem_closure_range`: for an s-finite measure on families,
  the measure of the families whose closed range contains `y` is a measurable function of `y`.
* `TauCeti.MeasureTheory.lintegral_measure_mem_closure_range`: for s-finite measures, the integral
  of that function is the integral of the measure of the closed range.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Topology

namespace TauCeti.MeasureTheory

variable {ι X : Type*} [Countable ι] [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- In a first-countable space, the countable families whose closed range contains a given point
form a measurable set. -/
theorem measurableSet_setOf_mem_closure_range [FirstCountableTopology X] (y : X) :
    MeasurableSet {x : ι → X | y ∈ closure (range x)} := by
  obtain ⟨U, hU, hb⟩ := (nhds_basis_opens y).exists_antitone_subbasis
  have h : {x : ι → X | y ∈ closure (range x)} = ⋂ n, ⋃ i, {x | x i ∈ U n} := by
    ext x
    simp [mem_closure_iff_nhds_basis hb.toHasBasis]
  rw [h]
  exact .iInter fun n ↦ .iUnion fun i ↦ (hU n).2.measurableSet.preimage (measurable_pi_apply i)

variable [SecondCountableTopology X]

/-- The pairs of a countable family `x` and a point `y` in the closure of its range form a
measurable set. -/
theorem measurableSet_mem_closure_range :
    MeasurableSet {p : (ι → X) × X | p.2 ∈ closure (range p.1)} := by
  have h : {p : (ι → X) × X | p.2 ∈ closure (range p.1)} =
      ⋂ o ∈ countableBasis X, {p | p.2 ∈ o}ᶜ ∪ ⋃ i, {p | p.1 i ∈ o} := by
    ext p
    simp only [mem_ofPred_eq, (isBasis_countableBasis X).mem_closure_iff,
      inter_comm _ (range _), inter_nonempty, exists_range_iff, mem_iInter,
      mem_union, mem_compl_iff, mem_iUnion, imp_iff_not_or]
  rw [h]
  refine .biInter (countable_countableBasis X) fun o ho ↦ ?_
  have ho := (isOpen_of_mem_countableBasis ho).measurableSet
  exact (ho.preimage measurable_snd).compl.union
    (.iUnion fun i ↦ ho.preimage ((measurable_pi_apply i).comp measurable_fst))

/-- For an s-finite measure `μ`, the measure of the closed range of a countable family is a
measurable function of the family. -/
theorem measurable_measure_closure_range (μ : Measure X) [SFinite μ] :
    Measurable fun x : ι → X ↦ μ (closure (range x)) :=
  measurable_measure_prodMk_left measurableSet_mem_closure_range

/-- For an s-finite measure `ν` on countable families, the measure of the families whose closed
range contains `y` is a measurable function of `y`. -/
theorem measurable_measure_mem_closure_range (ν : Measure (ι → X)) [SFinite ν] :
    Measurable fun y : X ↦ ν {x | y ∈ closure (range x)} :=
  measurable_measure_prodMk_right measurableSet_mem_closure_range

/-- **Tonelli's theorem for the closed range.** The `ν`-measure of the families whose closed range
contains `y`, integrated over `y` against `μ`, is the `ν`-integral of the `μ`-measure of the closed
range. Both measures are s-finite. -/
theorem lintegral_measure_mem_closure_range (ν : Measure (ι → X)) [SFinite ν] (μ : Measure X)
    [SFinite μ] :
    ∫⁻ y, ν {x | y ∈ closure (range x)} ∂μ = ∫⁻ x, μ (closure (range x)) ∂ν := by
  have h := measurableSet_mem_closure_range (ι := ι) (X := X)
  exact (Measure.prod_apply_symm h).symm.trans (Measure.prod_apply h)

end TauCeti.MeasureTheory
