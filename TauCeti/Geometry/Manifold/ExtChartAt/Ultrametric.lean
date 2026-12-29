/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Total disconnectedness of spaces with ultrametric charts

Inside a closed neighbourhood contained in a chart source, a sufficiently small
clopen ball in coordinates pulls back to a clopen set in the whole space.
-/

public section

open Filter Metric Set Topology

namespace ModelWithCorners

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H]

/-- A regular space charted on an ultrametric model is totally disconnected. -/
theorem totallyDisconnectedSpace_of_isUltrametricDist (I : ModelWithCorners 𝕜 E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [RegularSpace M]
    [IsUltrametricDist E] : TotallyDisconnectedSpace M := by
  have : T1Space M := I.t1Space M
  suffices TotallySeparatedSpace M by infer_instance
  refine totallySeparatedSpace_iff_exists_isClopen.mpr fun x y hxy ↦ ?_
  let e := extChartAt I x
  obtain ⟨K, hK, hclosed, hsub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (extChartAt_source_mem_nhds (I := I) x) (compl_singleton_mem_nhds hxy))
  have hpre : e.symm ⁻¹' K ∈ 𝓝 (e x) :=
    (continuousAt_extChartAt_symm x).preimage_mem_nhds (by rwa [extChartAt_to_inv])
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp hpre
  have hsmall : e.source ∩ e ⁻¹' ball (e x) r ⊆ K := by
    rintro z ⟨hz, hb⟩
    exact e.left_inv hz ▸ (show e.symm (e z) ∈ K from hrK hb)
  refine ⟨e.source ∩ e ⁻¹' ball (e x) r, ⟨?_, ?_⟩,
    ⟨mem_extChartAt_source x, mem_ball_self hr⟩, fun hy ↦ (hsub (hsmall hy)).2 rfl⟩
  · rw [show e.source ∩ e ⁻¹' ball (e x) r = K ∩ e ⁻¹' ball (e x) r from
      Subset.antisymm (fun _ hz ↦ ⟨hsmall hz, hz.2⟩) (fun _ hz ↦ ⟨(hsub hz.1).1, hz.2⟩)]
    have hc := (continuousOn_extChartAt x).mono (hsub.trans inter_subset_left)
    exact hc.preimage_isClosed_of_isClosed
      hclosed (IsUltrametricDist.isClosed_ball _ _)
  · exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_ball

end ModelWithCorners
