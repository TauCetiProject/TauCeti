/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Total separation of spaces with zero-dimensional chart models

Inside a closed neighbourhood contained in a chart source, a sufficiently small
clopen neighbourhood in coordinates pulls back to a clopen set in the whole space.
-/

public section

open Filter Set Topology

namespace ModelWithCorners

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H]

/-- A regular space charted on a zero-dimensional model is totally separated. -/
theorem totallySeparatedSpace_of_zeroDimensionalSpace (I : ModelWithCorners 𝕜 E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [RegularSpace M]
    [ZeroDimensionalSpace E] : TotallySeparatedSpace M := by
  have : T1Space M := I.t1Space M
  refine totallySeparatedSpace_iff_exists_isClopen.mpr fun x y hxy ↦ ?_
  let e := extChartAt I x
  obtain ⟨K, hK, hclosed, hsub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (extChartAt_source_mem_nhds (I := I) x) (compl_singleton_mem_nhds hxy))
  obtain ⟨U, ⟨hU, hx⟩, hUK⟩ := (nhds_basis_isClopen (e x)).mem_iff.mp
    (extChartAt_preimage_mem_nhds (I := I) hK)
  have hsmall : e.source ∩ e ⁻¹' U ⊆ K := by
    rintro z ⟨hz, hb⟩
    exact e.left_inv hz ▸ Set.mem_preimage.mp (hUK (Set.mem_preimage.mp hb))
  refine ⟨e.source ∩ e ⁻¹' U, ⟨?_, ?_⟩,
    ⟨mem_extChartAt_source x, Set.mem_preimage.mpr hx⟩, fun hy ↦ (hsub (hsmall hy)).2 rfl⟩
  · rw [show e.source ∩ e ⁻¹' U = K ∩ e ⁻¹' U from
      Subset.antisymm (fun _ hz ↦ ⟨hsmall hz, hz.2⟩) (fun _ hz ↦ ⟨(hsub hz.1).1, hz.2⟩)]
    have hc := (continuousOn_extChartAt x).mono (hsub.trans inter_subset_left)
    exact hc.preimage_isClosed_of_isClosed hclosed hU.isClosed
  · exact isOpen_extChartAt_preimage' x hU.isOpen

end ModelWithCorners
