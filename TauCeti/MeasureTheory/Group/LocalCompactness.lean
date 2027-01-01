/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.Ruzsa

/-!
# Local compactness from a positive compact set

A locally finite invariant measure that assigns positive mass to some compact set forces
local compactness of the group. This complements
`IsCompact.locallyCompactSpace_of_measure_ne_zero_of_group`, which assumes first countability
and only finiteness on compact sets. Here the measure version of Ruzsa's covering lemma
gives a finite cover of an identity neighbourhood by translates of a compact set.
-/

public section

open MeasureTheory
open scoped Pointwise Topology

/-- A compact set of positive measure for a locally finite left-invariant measure implies
local compactness of a topological group, without a countability or regularity assumption. -/
@[to_additive /-- A compact set of positive measure for a locally finite left-invariant measure
implies local compactness of an additive topological group, without a countability or regularity
assumption. -/]
theorem IsCompact.locallyCompactSpace_of_measure_ne_zero_of_group_of_isLocallyFiniteMeasure
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]
    {K : Set G} (hK : IsCompact K) (hμ : μ K ≠ 0) : LocallyCompactSpace G := by
  -- The closure is measurable even when the group is not Hausdorff.
  have hC := hK.closure
  have hμC : μ (closure K) ≠ 0 := fun h ↦ hμ (measure_mono_null subset_closure h)
  obtain ⟨U, hCU, hU, hμU⟩ := hC.exists_open_superset_measure_lt_top μ
  obtain ⟨V, hV, hVU⟩ := compact_open_separated_mul_left hC hU hCU
  obtain ⟨F, -, -, hcover⟩ := Measure.exists_finset_subset_mul_div
    isClosed_closure.measurableSet.nullMeasurableSet hμC (measure_ne_top_of_subset hVU hμU.ne)
  rw [div_eq_mul_inv] at hcover
  exact (F.finite_toSet.isCompact.mul (hC.mul hC.inv)).locallyCompactSpace_of_mem_nhds_of_group
    (Filter.mem_of_superset hV hcover)
