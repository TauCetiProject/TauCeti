/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Topology
public import TauCeti.Geometry.Manifold.IsManifold.Interior.Boundary

/-!
# Preconnectedness of the manifold interior

The intrinsic interior of a preconnected `C^n` manifold with `n ≠ 0` is preconnected,
including manifolds with boundary or corners.
This transfers preconnectedness to the open interior, where results for boundaryless manifolds
can be applied.

## Main results

* `ModelWithCorners.isPreconnected_interior`: the interior of a preconnected `C^n` manifold with
  `n ≠ 0` is preconnected.
-/

public section

open Manifold Metric Set
open scoped ContDiff Manifold Topology

namespace ModelWithCorners

private theorem exists_nhds_isPreconnected_inter_interior
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners 𝕜 E H}
    {n : ℕ∞ω} [IsManifold I n M]
    [NormedSpace ℝ E] (hn : n ≠ 0) (x : M) :
    ∃ U ∈ 𝓝 x, IsPreconnected (U ∩ I.interior M) := by
  let e := extChartAt I x
  obtain ⟨r, hr, hrTarget⟩ := Metric.mem_nhdsWithin_iff.mp
    (extChartAt_target_mem_nhdsWithin (I := I) x)
  let B := ball (e x) r
  let T := B ∩ interior (range I)
  let U := e.source ∩ e ⁻¹' B
  have hT : T ⊆ e.target :=
    (inter_subset_inter_right B interior_subset).trans hrTarget
  have hU : U ∈ 𝓝 x := Filter.inter_mem (extChartAt_source_mem_nhds (I := I) x)
    (extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (mem_extChartAt_source (I := I) x)
      (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))))
  have hInterior {y : M} (hy : y ∈ e.source) :
      y ∈ I.interior M ↔ e y ∈ interior (range I) := by
    have h := I.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas H x)
      (by rwa [← extChartAt_source I])
    exact h.trans ((extChartAt_target_eventuallyEqSet_of_mem (e.map_source hy)).mem_interior_iff)
  have hImage : e.symm '' T = U ∩ I.interior M := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hs := e.map_target (hT hz)
      have he := e.right_inv (hT hz)
      exact ⟨⟨hs, by simpa only [mem_preimage, he] using hz.1⟩,
        (hInterior hs).2 (by simpa only [he] using hz.2)⟩
    · rintro ⟨⟨hy, hyB⟩, hyI⟩
      exact ⟨e y, ⟨hyB, (hInterior hy).1 hyI⟩, e.left_inv hy⟩
  refine ⟨U, hU, ?_⟩
  rw [← hImage]
  exact ((convex_ball (e x) r).inter I.convex_range.interior).isPreconnected.image _
    ((continuousOn_extChartAt_symm x).mono hT)

/-- The intrinsic interior of a preconnected `C^n` manifold with `n ≠ 0`, possibly with
boundary or corners, is preconnected. -/
theorem isPreconnected_interior
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners 𝕜 E H}
    {n : ℕ∞ω} [IsManifold I n M]
    [PreconnectedSpace M] (hn : n ≠ 0) : IsPreconnected (I.interior M) := by
  wlog h𝕜 : IsRCLikeNormedField 𝕜
  · simpa [ModelWithCorners.interior, IsInteriorPoint,
      I.range_eq_univ_of_not_isRCLikeNormedField h𝕜] using
      (isPreconnected_univ : IsPreconnected (univ : Set M))
  let _ := IsRCLikeNormedField.rclike 𝕜
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  intro u v hu hv hcover hsu hsv
  have hclosed : (univ : Set M) ⊆ closure (I.interior M ∩ u) ∪ closure (I.interior M ∩ v) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.mpr hcover]
    exact fun x _ ↦ I.dense_interior hn x
  obtain ⟨x, -, hxu, hxv⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _
    isClosed_closure isClosed_closure hclosed
    (hsu.mono fun _ hy ↦ ⟨mem_univ _, subset_closure hy⟩)
    (hsv.mono fun _ hy ↦ ⟨mem_univ _, subset_closure hy⟩)
  obtain ⟨U, hU, hconn⟩ := exists_nhds_isPreconnected_inter_interior (I := I) hn x
  obtain ⟨y, hyU, hyI, hyu⟩ := mem_closure_iff_nhds.mp hxu U hU
  obtain ⟨z, hzU, hzI, hzv⟩ := mem_closure_iff_nhds.mp hxv U hU
  obtain ⟨w, hw, hwuv⟩ :=
    hconn u v hu hv (inter_subset_right.trans hcover) ⟨y, ⟨hyU, hyI⟩, hyu⟩ ⟨z, ⟨hzU, hzI⟩, hzv⟩
  exact ⟨w, hw.2, hwuv⟩

end ModelWithCorners
