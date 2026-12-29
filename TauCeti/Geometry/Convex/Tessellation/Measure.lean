/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Geometry.Convex.Tessellation.Basic

import TauCeti.Analysis.Convex.Measure

/-!
# The cells of a tessellation partition every Haar measure

Two distinct cells of a tessellation of a finite-dimensional real normed space are convex with
disjoint interiors, so they meet in a null set for every additive Haar measure `μ`
(`Convex.aedisjoint_of_disjoint_interior`). The cells cover the space and are countably many, so
they partition `μ` up to null sets: for every set `S`, the measures `μ (S ∩ K)` over the cells
`K` add up to `μ S`. Likewise almost every point lies in the interior of a cell, as the boundaries
of the cells are null sets.

## Main results

* `TauCeti.IsTessellation.tsum_measure_inter`: the measures of the parts of a set in the cells of
  a tessellation add up to its measure.
* `TauCeti.IsTessellation.measure_setOf_forall_notMem_interior`: the points in the interior of no
  cell form a null set.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti.IsTessellation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {T : Set (NonemptyCompacts E)}

/-- **The cells of a tessellation partition a Haar measure**: for every set `S`, the measures of
its parts `S ∩ K` in the cells `K` of a tessellation add up to the measure of `S`. -/
theorem tsum_measure_inter (hT : IsTessellation T) (S : Set E) :
    ∑' K : T, μ (S ∩ (K : NonemptyCompacts E)) = μ S := by
  have := hT.countable.to_subtype
  -- Replacing `S` by a measurable hull changes neither side, since the cells are measurable.
  have hS (K : T) : μ (S ∩ (K : NonemptyCompacts E)) =
      μ (toMeasurable μ S ∩ (K : NonemptyCompacts E)) :=
    (Measure.measure_toMeasurable_inter_of_sfinite K.val.isCompact.measurableSet S).symm
  rw [tsum_congr hS, ← measure_toMeasurable S, ← measure_iUnion₀, ← inter_iUnion, iUnion_subtype,
    hT.biUnion_eq_univ, inter_univ]
  · refine fun K L hKL ↦ ((hT.convex _ K.property).aedisjoint_of_disjoint_interior (μ := μ)
      (hT.convex _ L.property) ((hT.disjoint_interior_of_ne K.property L.property
        (Subtype.coe_injective.ne hKL)).mono_right interior_subset)).mono inter_subset_right
      inter_subset_right
  · exact fun K ↦ ((measurableSet_toMeasurable μ S).inter K.val.isCompact.measurableSet)
      |>.nullMeasurableSet

omit [FiniteDimensional ℝ E] in
/-- The points in the interior of no cell of a tessellation form a null set for every additive Haar
measure: they lie on the countably many boundaries of the convex cells. -/
theorem measure_setOf_forall_notMem_interior (hT : IsTessellation T) :
    μ {x | ∀ K ∈ T, x ∉ interior (K : Set E)} = 0 := by
  -- A cell is a compact neighbourhood of its interior points, so `E` is finite-dimensional (Riesz).
  obtain ⟨L, hL, -⟩ := hT.exists_mem 0
  obtain ⟨y, hy⟩ := hT.interior_nonempty L hL
  have := L.isCompact.locallyCompactSpace_of_mem_nhds_of_addGroup (mem_interior_iff_mem_nhds.1 hy)
  have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
  refine measure_mono_null (fun x hx ↦ ?_) ((measure_biUnion_null_iff hT.countable).2
    fun K hK ↦ (hT.convex K hK).addHaar_frontier μ)
  obtain ⟨K, hK, hxK⟩ := hT.exists_mem x
  exact mem_biUnion hK ⟨subset_closure hxK, hx K hK⟩

end TauCeti.IsTessellation
