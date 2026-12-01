/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Topology
public import TauCeti.Geometry.Manifold.IsManifold.Interior.Boundary
public import TauCeti.Geometry.Manifold.Boundary.Invariance

/-!
# Preconnectedness of the manifold interior

The intrinsic interior of a preconnected `C^n` manifold with `n ≠ 0` is preconnected,
including manifolds with boundary or corners.
This transfers preconnectedness to the open interior, where results for boundaryless manifolds
can be applied.

## Main results

* `ModelWithCorners.isPreconnected_interior`: the interior of a preconnected `C^n` manifold with
  `n ≠ 0` is preconnected.
* `ModelWithCorners.dense_interior_of_finiteDimensional`,
  `ModelWithCorners.isPreconnected_interior_of_finiteDimensional`: with a finite-dimensional
  model, the interior of a topological manifold with corners is dense, and preconnected when the
  manifold is, by the topological invariance of the boundary.
-/

public section

open Manifold Metric Set
open scoped ContDiff Manifold Topology

namespace ModelWithCorners

/-- Near any point, the interior points form a preconnected set, provided the extended chart at
that point detects interior points. -/
private theorem exists_nhds_isPreconnected_inter_interior_of_chart
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners 𝕜 E H}
    [NormedSpace ℝ E] (x : M)
    (hInterior : ∀ y ∈ (extChartAt I x).source,
      y ∈ I.interior M ↔ extChartAt I x y ∈ interior (range I)) :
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
  have hImage : e.symm '' T = U ∩ I.interior M := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hs := e.map_target (hT hz)
      have he := e.right_inv (hT hz)
      exact ⟨⟨hs, by simpa only [mem_preimage, he] using hz.1⟩,
        (hInterior _ hs).2 (by
          rw [show extChartAt I x (e.symm z) = z from he]
          exact hz.2)⟩
    · rintro ⟨⟨hy, hyB⟩, hyI⟩
      exact ⟨e y, ⟨hyB, (hInterior y hy).1 hyI⟩, e.left_inv hy⟩
  refine ⟨U, hU, ?_⟩
  rw [← hImage]
  exact ((convex_ball (e x) r).inter I.convex_range.interior).isPreconnected.image _
    ((continuousOn_extChartAt_symm x).mono hT)

/-- The interior of a preconnected charted space is preconnected when it is dense and every
extended preferred chart detects interior points. -/
private theorem isPreconnected_interior_of_chart
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners 𝕜 E H}
    [PreconnectedSpace M] (hdense : Dense (I.interior M))
    (hInterior : ∀ x, ∀ y ∈ (extChartAt I x).source,
      y ∈ I.interior M ↔ extChartAt I x y ∈ interior (range I)) :
    IsPreconnected (I.interior M) := by
  wlog h𝕜 : IsRCLikeNormedField 𝕜
  · simpa [ModelWithCorners.interior, IsInteriorPoint,
      I.range_eq_univ_of_not_isRCLikeNormedField h𝕜] using
      (isPreconnected_univ : IsPreconnected (univ : Set M))
  let _ := IsRCLikeNormedField.rclike 𝕜
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  intro u v hu hv hcover hsu hsv
  have hclosed : (univ : Set M) ⊆ closure (I.interior M ∩ u) ∪ closure (I.interior M ∩ v) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.mpr hcover]
    exact fun x _ ↦ hdense x
  obtain ⟨x, -, hxu, hxv⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _
    isClosed_closure isClosed_closure hclosed
    (hsu.mono fun _ hy ↦ ⟨mem_univ _, subset_closure hy⟩)
    (hsv.mono fun _ hy ↦ ⟨mem_univ _, subset_closure hy⟩)
  obtain ⟨U, hU, hconn⟩ :=
    exists_nhds_isPreconnected_inter_interior_of_chart (I := I) x (hInterior x)
  obtain ⟨y, hyU, hyI, hyu⟩ := mem_closure_iff_nhds.mp hxu U hU
  obtain ⟨z, hzU, hzI, hzv⟩ := mem_closure_iff_nhds.mp hxv U hU
  obtain ⟨w, hw, hwuv⟩ :=
    hconn u v hu hv (inter_subset_right.trans hcover) ⟨y, ⟨hyU, hyI⟩, hyu⟩ ⟨z, ⟨hzU, hzI⟩, hzv⟩
  exact ⟨w, hw.2, hwuv⟩

/-- The intrinsic interior of a preconnected `C^n` manifold with `n ≠ 0`, possibly with
boundary or corners, is preconnected. -/
theorem isPreconnected_interior
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners 𝕜 E H}
    {n : ℕ∞ω} [IsManifold I n M]
    [PreconnectedSpace M] (hn : n ≠ 0) : IsPreconnected (I.interior M) :=
  isPreconnected_interior_of_chart (I.dense_interior hn) fun x y hy ↦
    (I.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas H x)
      (by rwa [← extChartAt_source I])).trans
      ((extChartAt_target_eventuallyEqSet_of_mem
        ((extChartAt I x).map_source hy)).mem_interior_iff)

/-- **The interior of a topological manifold with corners is dense.** On a charted space modelled
with corners on a finite-dimensional space, no smoothness is needed: every chart detects interior
points, by the topological invariance of the boundary. -/
theorem dense_interior_of_finiteDimensional
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners 𝕜 E H} :
    Dense (I.interior M) := by
  intro x
  have hx := (continuousAt_extChartAt_symm (I := I) x).continuousWithinAt.mem_closure_image
    (extChartAt_target_subset_closure_interior (mem_extChartAt_target (I := I) x))
  rw [(extChartAt I x).left_inv (mem_extChartAt_source x)] at hx
  refine closure_mono ?_ hx
  rintro y ⟨z, hz, rfl⟩
  have hz' := interior_subset hz
  have hsrc : (extChartAt I x).symm z ∈ (chartAt H x).source := by
    simpa only [extChartAt_source] using (extChartAt I x).map_target hz'
  apply (I.isInteriorPoint_iff_mem_interior_range_of_finiteDimensional hsrc).2
  have h := (extChartAt I x).right_inv hz'
  rw [extChartAt_coe, Function.comp_apply] at h
  rw [h]
  exact interior_mono (extChartAt_target_subset_range x) hz

/-- **The interior of a preconnected topological manifold with corners is preconnected.** On a
charted space modelled with corners on a finite-dimensional space, no smoothness is needed: every
chart detects interior points, by the topological invariance of the boundary. -/
theorem isPreconnected_interior_of_finiteDimensional
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners 𝕜 E H}
    [PreconnectedSpace M] : IsPreconnected (I.interior M) :=
  isPreconnected_interior_of_chart dense_interior_of_finiteDimensional fun x y hy ↦ by
    rw [extChartAt_source] at hy
    rw [extChartAt_coe, Function.comp_apply]
    exact I.isInteriorPoint_iff_mem_interior_range_of_finiteDimensional hy

end ModelWithCorners
