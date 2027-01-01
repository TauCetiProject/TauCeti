/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.Separation.Regular

/-!
# Zero-dimensionality of spaces with zero-dimensional chart models

Inside a closed neighbourhood contained in a chart source, a sufficiently small
clopen neighbourhood in coordinates pulls back to a clopen set in the whole space.
-/

public section

open Filter Set Topology

/-- A regular space charted on a zero-dimensional space is zero-dimensional. -/
theorem ChartedSpace.zeroDimensionalSpace (H M : Type*) [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] [RegularSpace M] [ZeroDimensionalSpace H] :
    ZeroDimensionalSpace M := by
  refine zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mpr
    (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ IsClopen.isOpen h)
      fun x V hxV hV ↦ ?_)
  let e := chartAt H x
  obtain ⟨K, hK, hclosed, hsub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (chart_source_mem_nhds H x) (hV.mem_nhds hxV))
  rw [← e.symm_map_nhds_eq (mem_chart_source H x), mem_map] at hK
  obtain ⟨U, ⟨hU, hx⟩, hUK⟩ := (nhds_basis_isClopen (e x)).mem_iff.mp hK
  have hsmall : e.source ∩ e ⁻¹' U ⊆ K := by
    rintro z ⟨hz, hb⟩
    exact e.left_inv hz ▸ Set.mem_preimage.mp (hUK (Set.mem_preimage.mp hb))
  refine ⟨e.source ∩ e ⁻¹' U, ⟨?_, e.isOpen_inter_preimage hU.isOpen⟩,
    ⟨mem_chart_source H x, Set.mem_preimage.mpr hx⟩, hsmall.trans (hsub.trans inter_subset_right)⟩
  · rw [show e.source ∩ e ⁻¹' U = K ∩ e ⁻¹' U from
      Subset.antisymm (fun _ hz ↦ ⟨hsmall hz, hz.2⟩) (fun _ hz ↦ ⟨(hsub hz.1).1, hz.2⟩)]
    have hc := e.continuousOn.mono (hsub.trans inter_subset_left)
    exact hc.preimage_isClosed_of_isClosed hclosed hU.isClosed
