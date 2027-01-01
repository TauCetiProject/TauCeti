/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Chart.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Pi.Neighborhood
import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Buffered chart cores and compact coverage
-/

section

public section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- A closed polyhedral core for rectification and a compact inner region for retaining
coverage throughout a finite sequence of sufficiently small later perturbations. -/
structure BufferedChartCore (I : ModelWithCorners ℝ E H) (x : M) where
  /-- The closed convex polyhedral core, in chart coordinates, which is rectified. -/
  core : Set E
  /-- The compact inner region, in chart coordinates, whose covering is retained. -/
  inner : Set E
  /-- The compact patch in the chart target containing a buffer around the core. -/
  patch : Set E
  /-- The buffer radius around the core. -/
  radius : ℝ
  /-- The radius around the core on which the cutoff is identically one. -/
  plateau : ℝ
  /-- The smooth cutoff, equal to one near the core and supported near it. -/
  cutoff : E → ℝ
  polyhedral : IsConvexPolyhedron core
  compact_core : IsCompact core
  compact_inner : IsCompact inner
  compact_patch : IsCompact patch
  center_mem : extChartAt I x x ∈ interior inner
  inner_subset : inner ⊆ interior core
  patch_target : patch ⊆ (extChartAt I x).target
  radius_pos : 0 < radius
  plateau_pos : 0 < plateau
  buffer : cthickening radius core ⊆ patch
  smooth_cutoff : ContDiff ℝ ∞ cutoff
  cutoff_unit : MapsTo cutoff univ (Icc 0 1)
  cutoff_support : support cutoff ⊆ thickening (radius / 2) core
  cutoff_one : EqOn cutoff (fun _ => 1) (cthickening plateau core)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The inner chart interiors form open subsets of the manifold. -/
theorem BufferedChartCore.isOpen_inner_preimage {x : M} (d : BufferedChartCore I x) :
    IsOpen ((extChartAt I x).source ∩ extChartAt I x ⁻¹' interior d.inner) :=
  (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_interior

/-- In a finite-dimensional real normed space, the coordinate polyhedral basis transfers
through any linear equivalence with a finite product of real lines. -/
private theorem exists_polyhedron_mem_nhds {p : E} {U : Set E} (hU : U ∈ 𝓝 p) :
    ∃ A ∈ 𝓝 p, IsConvexPolyhedron A ∧ A ⊆ U := by
  let d := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have hV : e.symm ⁻¹' U ∈ 𝓝 (e p) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa only [e.symm_apply_apply] using hU)
  obtain ⟨A, hA, hAP, hAU⟩ := exists_isConvexPolyhedron_mem_nhds_pi hV
  exact ⟨e ⁻¹' A, e.continuous.continuousAt.preimage_mem_nhds hA,
    hAP.preimage e.toContinuousLinearMap.toContinuousAffineMap,
    fun y hy => by simpa only [mem_preimage, e.symm_apply_apply] using hAU hy⟩

/-- Every chart center admits a compact polyhedral core, a compact inner neighbourhood
and a smooth cutoff with a positive support buffer inside the chart target. -/
theorem exists_bufferedChartCore (x : M) : Nonempty (BufferedChartCore I x) := by
  let φ := extChartAt I x
  let p := φ x
  have hp : p ∈ φ.target := φ.map_source (mem_extChartAt_source x)
  obtain ⟨R, hR, hRT⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_extChartAt_target (I := I) x).mem_nhds hp)
  let U := closedBall p R
  have hU : IsCompact U := isCompact_closedBall _ _
  obtain ⟨A, hAp, hAP, hAU⟩ := exists_polyhedron_mem_nhds (ball_mem_nhds p hR)
  have hAi : A ⊆ interior U := hAU.trans
    (interior_maximal ball_subset_closedBall isOpen_ball)
  have hAc : IsCompact A := hU.of_isClosed_subset hAP.isClosed (hAi.trans interior_subset)
  obtain ⟨s, hs, hsA⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hAp))
  let D := closedBall p s
  have hDp : p ∈ interior D :=
    interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hs)
  obtain ⟨δ, hδ, hδA⟩ := hAc.exists_cthickening_subset_open isOpen_interior hAi
  have hB : A ⊆ thickening (δ / 2) A := self_subset_thickening (half_pos hδ) _
  obtain ⟨r, hr, hrB⟩ := hAc.exists_cthickening_subset_open isOpen_thickening hB
  obtain ⟨θ, hθ, hθrange, hθsup, hθone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    isOpen_thickening isClosed_cthickening hrB
  exact ⟨⟨A, D, U, δ, r, θ, hAP, hAc, isCompact_closedBall _ _, hU, hDp, hsA, hRT,
    hδ, hr, hδA.trans interior_subset, hθ, fun z _ => hθrange (mem_range_self z), hθsup.subset,
    fun z hz => (hθone z).1 hz⟩⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- If each point is supplied with one buffered core, finitely many of the inner
chart interiors cover a compact manifold. -/
theorem exists_finite_bufferedChartCore_cover [CompactSpace M]
  (d : ∀ x : M, BufferedChartCore I x) :
    ∃ s : Finset M, ∀ y : M, ∃ x ∈ s,
      y ∈ (extChartAt I x).source ∩ extChartAt I x ⁻¹' interior (d x).inner := by
  let W (x : M) := (extChartAt I x).source ∩ extChartAt I x ⁻¹' interior (d x).inner
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover' (fun x _ => W x)
    fun x _ => (d x).isOpen_inner_preimage.mem_nhds ⟨mem_extChartAt_source x, (d x).center_mem⟩
  refine ⟨s.image Subtype.val, fun y => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hs (mem_univ y))
  obtain ⟨hi, hy⟩ := mem_iUnion.mp hi
  exact ⟨i, Finset.mem_image_of_mem _ hi, hy⟩

end TauCeti

end

end

section

public section

open Set Metric Function

namespace TauCeti

variable {X M V : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace M]
  [MetricSpace V]

/-- Given a compact core in the interior of a matched part, there is a positive uniform
ambient distance tolerance within which any new homeomorphic parametrization still covers
the core by the interior of that part. -/
theorem exists_pos_subset_image_interior_of_uniformly_close
    {e : M → V} (he : Continuous e) (hei : Injective e)
    (f : X ≃ₜ M) {K : Set M} {S : Set X} (hK : IsCompact K) (hKS : K ⊆ f '' interior S) :
    ∃ ε > (0 : ℝ), ∀ g : X ≃ₜ M, (∀ x, dist (e (g x)) (e (f x)) < ε) →
      K ⊆ g '' interior S := by
  let bad := (e ∘ f) '' (interior S)ᶜ
  have hbad : IsClosed bad :=
    (isOpen_interior.isClosed_compl.isCompact.image (he.comp f.continuous)).isClosed
  have hKbad : e '' K ⊆ badᶜ := by
    rintro _ ⟨y, hy, rfl⟩ ⟨a, ha, hya⟩
    obtain ⟨b, hb, hby⟩ := hKS hy
    have hab : a = b := f.injective (hei (hya.trans (congrArg e hby).symm))
    exact ha (hab ▸ hb)
  obtain ⟨ε, hε, hsub⟩ := (hK.image he).exists_cthickening_subset_open hbad.isOpen_compl hKbad
  refine ⟨ε, hε, fun g hg y hy => ?_⟩
  refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
  by_contra hno
  have hn : e (f (g.symm y)) ∈ bad :=
    mem_image_of_mem _ hno
  have hh : e (f (g.symm y)) ∈ thickening ε (e '' K) := by
    refine mem_thickening_iff.mpr ⟨e y, mem_image_of_mem _ hy, ?_⟩
    rw [dist_comm]
    simpa only [g.apply_symm_apply] using hg (g.symm y)
  exact hsub (thickening_subset_cthickening _ _ hh) hn

end TauCeti

end

end

section

public section

noncomputable section

open Set Function
open scoped Manifold

namespace TauCeti.BufferedChartCore

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {x : M}

/-- The rectification core lies in the chart target. -/
theorem core_target (d : BufferedChartCore I x) : d.core ⊆ (extChartAt I x).target := by
  have h : d.core ⊆ Metric.cthickening d.radius d.core := Metric.self_subset_cthickening d.core
  exact h.trans (d.buffer.trans d.patch_target)

/-- The compact region in the manifold associated with an inner chart core. -/
def innerRegion (d : BufferedChartCore I x) : Set M := (extChartAt I x).symm '' d.inner

/-- The region added at the chart step, read in the manifold. -/
@[expose] def coreRegion (d : BufferedChartCore I x) : Set M :=
  (extChartAt I x).source ∩ extChartAt I x ⁻¹' d.core

/-- The inner region is compact. -/
theorem isCompact_innerRegion (d : BufferedChartCore I x) : IsCompact d.innerRegion :=
  d.compact_inner.image_of_continuousOn ((continuousOn_extChartAt_symm x).mono
    (d.inner_subset.trans (interior_subset.trans d.core_target)))

/-- The entire inner region lies in the interior of the rectification core. -/
theorem innerRegion_subset_interior_coreRegion (d : BufferedChartCore I x) :
    d.innerRegion ⊆ interior d.coreRegion := by
  let φ := extChartAt I x
  have hO : IsOpen (φ.source ∩ φ ⁻¹' interior d.core) :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_interior
  apply Subset.trans _
    (interior_maximal (inter_subset_inter_right _ (preimage_mono interior_subset)) hO)
  rintro _ ⟨y, hy, rfl⟩
  have hyt := d.core_target (interior_subset (d.inner_subset hy))
  refine ⟨φ.map_target hyt, ?_⟩
  change φ (φ.symm y) ∈ interior d.core
  rw [φ.right_inv hyt]
  exact d.inner_subset hy

/-- The open neighbourhood used in the finite cover lies in the corresponding compact
inner region. -/
theorem inner_preimage_subset_innerRegion (d : BufferedChartCore I x) :
    (extChartAt I x).source ∩ extChartAt I x ⁻¹' interior d.inner ⊆ d.innerRegion := by
  intro y hy
  exact ⟨extChartAt I x y, interior_subset hy.2, (extChartAt I x).left_inv hy.1⟩

/-- With a sufficiently small perturbation, adjoining a rectified chart core retains
the previously covered compact set and gains the corresponding compact inner region. -/
theorem exists_pos_union_subset_image_interior {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetricSpace V] (d : BufferedChartCore I x) {e : M → V} (he : Continuous e) (hei : Injective e)
    (f : X ≃ₜ M) {C : Set M} {S : Set X} (hC : IsCompact C) (hCS : C ⊆ f '' interior S) :
    ∃ ε > (0 : ℝ), ∀ g : X ≃ₜ M, (∀ z, dist (e (g z)) (e (f z)) < ε) →
      C ∪ d.innerRegion ⊆ g '' interior (S ∪ g ⁻¹' d.coreRegion) := by
  obtain ⟨ε, hε, hstep⟩ := exists_pos_subset_image_interior_of_uniformly_close he hei f hC hCS
  refine ⟨ε, hε, fun g hg => union_subset ?_ ?_⟩
  · exact (hstep g hg).trans (image_mono (interior_mono subset_union_left))
  · intro y hy
    have hsub : g ⁻¹' interior d.coreRegion ⊆ S ∪ g ⁻¹' d.coreRegion :=
      (preimage_mono interior_subset).trans subset_union_right
    have hmem : g.symm y ∈ g ⁻¹' interior d.coreRegion := by
      change g (g.symm y) ∈ interior d.coreRegion
      rw [g.apply_symm_apply]
      exact d.innerRegion_subset_interior_coreRegion hy
    exact ⟨g.symm y, interior_maximal hsub (isOpen_interior.preimage g.continuous) hmem,
      g.apply_symm_apply y⟩

end TauCeti.BufferedChartCore

end

end

end
