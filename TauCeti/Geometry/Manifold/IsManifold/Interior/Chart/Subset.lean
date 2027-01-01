/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart

/-!
# Charts onto open subsets of the model vector space

Let `M` be a topological space charted on a model with corners `I` over a normed space `E`, over any
nontrivially normed field. A chart composed with `ModelWithCorners.interiorChart` is an open partial
homeomorphism from `M` to `E`, defined on the interior points of the chart. Since interior points
are dense, every nonempty open subset of `M` contains the nonempty source of such a map, even near
the boundary. No smooth structure is involved.

## Main results

* `ModelWithCorners.exists_openPartialHomeomorph_source_subset`: every nonempty open subset of a
  manifold with corners contains the nonempty source of an open partial homeomorphism to `E`.
-/

public section

open Set Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace ModelWithCorners

include I in
/-- Every nonempty open subset of a manifold with corners contains the nonempty source of an open
partial homeomorphism to the model vector space. -/
theorem exists_openPartialHomeomorph_source_subset {O : Set M} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ φ : OpenPartialHomeomorph M E, φ.source ⊆ O ∧ φ.source.Nonempty := by
  obtain ⟨x, hx⟩ := hne
  -- The range of `I` lies in the closure of its interior, so `O` contains interior points.
  obtain ⟨r, hr, hrs⟩ := TauCeti.exists_ball_inter_range_subset_extChartAt (I := I) (hO.mem_nhds hx)
  have hxr : extChartAt I x x ∈ range I := mem_range_self _
  obtain ⟨y, hyr, hyI⟩ := mem_closure_iff.1 (I.range_subset_closure_interior hxr) _
    Metric.isOpen_ball (Metric.mem_ball_self hr)
  obtain ⟨hyt, hyO⟩ := hrs ⟨hyr, interior_subset hyI⟩
  refine ⟨((chartAt H x).trans I.interiorChart).restrOpen O hO, ?_, (extChartAt I x).symm y, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_subset_right
  · have hys := (extChartAt I x).map_target hyt
    have hr := (extChartAt I x).right_inv hyt
    rw [extChartAt_source] at hys
    rw [extChartAt_coe, Function.comp_apply] at hr
    rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source,
      interiorChart_source]
    exact ⟨⟨hys, by rwa [mem_preimage, mem_preimage, hr]⟩, hyO⟩

end ModelWithCorners
