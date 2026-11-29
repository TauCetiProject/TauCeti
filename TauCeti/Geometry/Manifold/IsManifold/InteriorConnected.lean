/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Preconnectedness of the manifold interior

Small chart neighborhoods of a manifold with boundary or corners meet its interior in preconnected
sets, and every point lies in the closure of the interior. Hence the interior of a preconnected
manifold is preconnected.

## Main results

* `ModelWithCorners.isPreconnected_interior`: the interior of a preconnected manifold is
  preconnected.
-/

public section

open Manifold Metric Set
open scoped Manifold Topology

namespace ModelWithCorners

private theorem exists_nhds_isPreconnected_inter_interior
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    (x : M) : ∃ U ∈ 𝓝 x, IsPreconnected (U ∩ I.interior M) ∧ x ∈ closure (I.interior M) := by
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
    have h := I.isInteriorPoint_iff_of_mem_atlas one_ne_zero (chart_mem_atlas H x)
      (show y ∈ (chartAt H x).source by rwa [← extChartAt_source I])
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
  refine ⟨U, hU, ?_, ?_⟩
  · rw [← hImage]
    exact ((convex_ball (e x) r).inter I.convex_range.interior).isPreconnected.image _
      ((continuousOn_extChartAt_symm x).mono hT)
  · have hx : e x ∈ closure T := Metric.isOpen_ball.inter_closure
      ⟨Metric.mem_ball_self hr, I.range_subset_closure_interior
        (extChartAt_target_subset_range x (mem_extChartAt_target x))⟩
    have hx' := (continuousAt_extChartAt_symm (I := I) x).continuousWithinAt.mem_closure_image hx
    rw [show e.symm (e x) = x from e.left_inv (mem_extChartAt_source x), hImage] at hx'
    exact closure_mono inter_subset_right hx'

/-- The manifold interior of a preconnected manifold, possibly with boundary or corners, is
preconnected. -/
theorem isPreconnected_interior
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    [PreconnectedSpace M] : IsPreconnected (I.interior M) := by
  intro u v hu hv hcover hsu hsv
  have hclosed : (univ : Set M) ⊆ closure (I.interior M ∩ u) ∪ closure (I.interior M ∩ v) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.mpr hcover]
    exact fun x _ ↦ (exists_nhds_isPreconnected_inter_interior (I := I) x).choose_spec.2.2
  obtain ⟨x, -, hxu, hxv⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _
    isClosed_closure isClosed_closure hclosed
    (hsu.mono fun _ hy ↦ ⟨mem_univ _, subset_closure hy⟩)
    (hsv.mono fun _ hy ↦ ⟨mem_univ _, subset_closure hy⟩)
  obtain ⟨U, hU, hconn, -⟩ := exists_nhds_isPreconnected_inter_interior (I := I) x
  obtain ⟨y, hyU, hyI, hyu⟩ := mem_closure_iff_nhds.mp hxu U hU
  obtain ⟨z, hzU, hzI, hzv⟩ := mem_closure_iff_nhds.mp hxv U hU
  obtain ⟨w, hw, hwuv⟩ :=
    hconn u v hu hv (inter_subset_right.trans hcover) ⟨y, ⟨hyU, hyI⟩, hyu⟩ ⟨z, ⟨hzU, hzI⟩, hzv⟩
  exact ⟨w, hw.2, hwuv⟩

end ModelWithCorners
