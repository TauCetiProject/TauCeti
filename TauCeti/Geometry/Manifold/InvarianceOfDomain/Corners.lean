/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Convex.Punctured
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart

/-!
# Local topology of manifolds with corners

Let `M` be a topological space charted on a model with corners `I` over a finite-dimensional real
normed space `E`. No smooth structure is involved. This file proves three facts about the local
topology of `M` that hold at boundary points and corners as well as in the interior.

* Invariance of domain: a continuous injection into `M` from an open subset of a manifold without
  boundary of the same dimension has open image. In particular its image avoids the boundary.
* Every nonempty open subset of `M` contains the source of a chart onto an open subset of `E`.
* If `E` has dimension greater than one, every point of `M` has arbitrarily small neighbourhoods
  that stay connected when the point is removed.

## Main results

* `IsOpen.image_of_continuousOn_of_injOn_of_modelWithCorners`: invariance of domain for maps into a
  manifold with corners.
* `ModelWithCorners.exists_openPartialHomeomorph_source_subset`: charts onto open subsets of `E` in
  every nonempty open subset.
* `ModelWithCorners.exists_mem_nhds_subset_isPreconnected_sdiff_singleton`: small neighbourhoods
  that are connected without their centre.

## References

* A. Hatcher, *Algebraic Topology*, Theorem 2B.3 (invariance of domain).
-/

public section

open Module Set Topology
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

include I in
/-- **Invariance of domain for manifolds with corners.** Let `M` be charted on a model with corners
over a finite-dimensional real normed space `E`, and let `N` be a topological manifold without
boundary, charted on a real normed space `F` with `finrank ℝ F = finrank ℝ E`. If `f : N → M` is
continuous and injective on an open set `U`, then `f '' U` is open. -/
theorem IsOpen.image_of_continuousOn_of_injOn_of_modelWithCorners [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : Type*} [TopologicalSpace N]
    [ChartedSpace F N] (hEF : finrank ℝ F = finrank ℝ E) {f : N → M} {U : Set N}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : InjOn f U) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  -- In the chart at `f z`, the map takes values in `E`, where invariance of domain applies.
  let e := chartAt H (f z)
  let V := U ∩ f ⁻¹' e.source
  have hV : IsOpen V := hf.isOpen_inter_preimage hU e.open_source
  have hg : ContinuousOn (fun y ↦ I (e (f y))) V :=
    I.continuous.comp_continuousOn (e.continuousOn.comp (hf.mono inter_subset_left) fun _ h ↦ h.2)
  have hginj : InjOn (fun y ↦ I (e (f y))) V := fun x hx y hy h ↦
    hinj hx.1 hy.1 (e.injOn hx.2 hy.2 (I.injective h))
  have hopen : IsOpen ((fun y ↦ I (e (f y))) '' V) :=
    hV.image_of_continuousOn_of_injOn hg hginj hEF
  have hW : IsOpen (e.source ∩ e ⁻¹' (I ⁻¹' ((fun y ↦ I (e (f y))) '' V))) :=
    e.isOpen_inter_preimage (hopen.preimage I.continuous)
  have hzs : f z ∈ e.source := mem_chart_source H (f z)
  refine Filter.mem_of_superset (hW.mem_nhds ⟨hzs, z, ⟨hz, hzs⟩, rfl⟩) ?_
  rintro x ⟨hx, y, hy, hxy⟩
  exact ⟨y, hy.1, e.injOn hy.2 hx (I.injective hxy)⟩

namespace ModelWithCorners

include I in
/-- Every nonempty open subset of a manifold with corners contains the nonempty source of an open
partial homeomorphism to the model vector space. -/
theorem exists_openPartialHomeomorph_source_subset {O : Set M} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ φ : OpenPartialHomeomorph M E, φ.source ⊆ O ∧ φ.source.Nonempty := by
  obtain ⟨x, hx⟩ := hne
  -- The range of `I` lies in the closure of its interior, so `O` contains interior points.
  have hnhds : (extChartAt I x).symm ⁻¹' O ∩ (extChartAt I x).target ∈
      𝓝[range I] extChartAt I x x := by
    refine Filter.inter_mem ?_ (extChartAt_target_mem_nhdsWithin x)
    rw [← Filter.mem_map, map_extChartAt_symm_nhdsWithin_range]
    exact hO.mem_nhds hx
  obtain ⟨W, hW, hxW, hWs⟩ := mem_nhdsWithin.1 hnhds
  have hxr : extChartAt I x x ∈ range I := mem_range_self _
  obtain ⟨y, hyW, hyI⟩ := mem_closure_iff.1 (I.range_subset_closure_interior hxr) W hW hxW
  obtain ⟨hyO, hyt⟩ := hWs ⟨hyW, interior_subset hyI⟩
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

include I in
/-- Every point `x` of a manifold with corners of dimension greater than one has arbitrarily small
neighbourhoods `V` for which `V \ {x}` is preconnected. The point may lie on the boundary. -/
theorem exists_mem_nhds_subset_isPreconnected_sdiff_singleton (h : 1 < Module.rank ℝ E) {x : M}
    {U : Set M} (hU : U ∈ 𝓝 x) : ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V \ {x}) := by
  set φ := extChartAt I x
  have hnhds : φ.symm ⁻¹' U ∩ φ.target ∈ 𝓝[range I] φ x := by
    refine Filter.inter_mem ?_ (extChartAt_target_mem_nhdsWithin x)
    rwa [← Filter.mem_map, map_extChartAt_symm_nhdsWithin_range]
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
  set s := Metric.ball (φ x) r ∩ range I
  have hxs : φ x ∈ s := ⟨Metric.mem_ball_self hr, mem_range_self _⟩
  have hst : s ⊆ φ.target := fun y hy ↦ (hrs hy).2
  have hsV : φ.symm '' s ∈ 𝓝 x := by
    rw [← map_extChartAt_symm_nhdsWithin_range (I := I) x]
    exact Filter.image_mem_map (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds _ hr)) self_mem_nhdsWithin)
  refine ⟨φ.symm '' s, hsV, image_subset_iff.2 fun y hy ↦ (hrs hy).1, ?_⟩
  -- In the chart the neighbourhood is convex with an interior point.
  have hsint : (interior s).Nonempty := by
    obtain ⟨y, hy, hyI⟩ := mem_closure_iff.1 (I.range_subset_closure_interior hxs.2)
      _ Metric.isOpen_ball hxs.1
    exact ⟨y, by rw [interior_inter, Metric.isOpen_ball.interior_eq]; exact ⟨hy, hyI⟩⟩
  have hsdiff : φ.symm '' s \ {x} = φ.symm '' (s \ {φ x}) := by
    rw [(φ.symm.injOn.mono hst).image_sdiff_subset (singleton_subset_iff.2 hxs), image_singleton,
      extChartAt_to_inv]
  rw [hsdiff]
  exact (((convex_ball _ r).inter I.convex_range).isPreconnected_sdiff_singleton h hsint _).image _
    ((continuousOn_extChartAt_symm x).mono (sdiff_subset.trans hst))

end ModelWithCorners
