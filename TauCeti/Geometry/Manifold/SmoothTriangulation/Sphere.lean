/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Normalize
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.Analysis.Convex.Radial.Projection

/-!
# Smooth triangulations of spheres by radial projection

Let `E` be a real inner product space of dimension `n + 1` and `b` an affine basis of `E`, indexed
by `Fin (n + 2)`, whose convex hull, a full-dimensional simplex, has the origin in its interior. A
point of the realization of the boundary `∂Δⁿ⁺¹` of the standard `(n + 1)`-simplex
(`AbstractSimplicialComplex.standardSuccSimplexBoundary n`) has barycentric coordinates `x`, and
`∑ i, x i • b i` is the corresponding point on the frontier of the simplex. Projecting it radially
onto the unit sphere gives a homeomorphism `|∂Δⁿ⁺¹| ≃ₜ Sⁿ`
(`AffineBasis.realizationBoundaryHomeomorphSphere`). It is an analytic smooth triangulation of
the sphere with its standard manifold structure
(`AffineBasis.isSmoothTriangulation_realizationBoundaryHomeomorphSphere`): on each closed face it
is the analytic map `v ↦ v / ‖v‖` composed with a linear map, and its differential is injective
because the affine span of a proper face of the simplex misses the origin. The definition of a
smooth triangulation asks for smoothness on each closed face only, not across the edges of the
simplex.

For `n = 1` this is the triangulation of the circle by `∂Δ²`, sending each edge radially onto an
arc, and for `n = 2` the triangulation of `S²` by the radially projected boundary of a
tetrahedron. Every unit sphere has such a triangulation
(`TauCeti.exists_isSmoothTriangulation_sphere`): translate any affine basis by its centroid.

## Main results

* `AffineBasis.realizationBoundaryHomeomorphSphere`: the radial projection of the boundary of the
  simplex spanned by `b` onto the unit sphere, as a homeomorphism from `|∂Δⁿ⁺¹|`.
* `AffineBasis.coe_realizationBoundaryHomeomorphSphere_apply`: it sends a point with barycentric
  coordinates `x` to the normalization of `∑ i, x i • b i`.
* `AffineBasis.isSmoothTriangulation_realizationBoundaryHomeomorphSphere`: it is an analytic
  smooth triangulation of the unit sphere.
* `TauCeti.exists_isSmoothTriangulation_sphere`: the unit sphere of an `(n + 1)`-dimensional
  inner product space has an analytic triangulation by `∂Δⁿ⁺¹`.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Definition 8.3 (`Cʳ` triangulations).
-/

public section

noncomputable section

open Set Function Metric Module NormedSpace Topology AbstractSimplicialComplex TauCeti.SetLike
open scoped Manifold ContDiff RealInnerProductSpace

namespace AffineBasis

section Normed

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (b : AffineBasis (Fin (n + 2)) ℝ E)

/-- The point of the frontier of the simplex spanned by `b` with barycentric coordinates `x` has
coordinates `x`. -/
private theorem coord_sum_smul (x : Realization (standardSuccSimplexBoundary n))
    (i : Fin (n + 2)) :
    b.coord i (∑ j, x.val j • b j) = x.val i := by
  have hsum : ∑ j, x.val j = 1 :=
    Realization.sum_eq_one_of_support_subset _ x (Finset.subset_univ _)
  rw [← Finset.affineCombination_eq_linear_combination _ _ _ hsum]
  exact b.coord_apply_combination_of_mem (Finset.mem_univ i) hsum

/-- The frontier of the simplex spanned by `b` consists of the points with nonnegative barycentric
coordinates, one of which vanishes. -/
private theorem mem_frontier_convexHull_iff {y : E} :
    y ∈ frontier (convexHull ℝ (range b)) ↔ (∀ i, 0 ≤ b.coord i y) ∧ ∃ i, b.coord i y = 0 := by
  have hclosed : IsClosed (convexHull ℝ (range b)) :=
    ((finite_range b).isCompact_convexHull ℝ).isClosed
  rw [frontier, hclosed.closure_eq, b.interior_convexHull, b.convexHull_eq_nonneg_coord]
  simp only [mem_sdiff, mem_ofPred_eq, not_forall, not_lt]
  exact and_congr_right fun h => exists_congr fun i => (h i).ge_iff_eq'

/-- The point `∑ i, x i • b i` with barycentric coordinates `x` in `|∂Δⁿ⁺¹|` lies on the frontier
of the simplex spanned by `b`. -/
private theorem sum_smul_mem_frontier (x : Realization (standardSuccSimplexBoundary n)) :
    ∑ j, x.val j • b j ∈ frontier (convexHull ℝ (range b)) := by
  rw [mem_frontier_convexHull_iff]
  simp only [coord_sum_smul]
  refine ⟨Realization.nonneg _ x, ?_⟩
  have hsupp := (mem_standardSuccSimplexBoundary_iff.mp (support_mem _ x)).2
  obtain ⟨i, -, hi⟩ := Finset.exists_of_ssubset hsupp
  exact ⟨i, Finsupp.notMem_support_iff.mp hi⟩

/-- The affine span of the vertices of a proper face of the simplex spanned by `b` lies in the
hyperplane where a missing barycentric coordinate vanishes, so it misses every point at which all
barycentric coordinates are positive, such as an interior point. -/
private theorem notMem_affineSpan_of_ne_univ {σ : Finset (Fin (n + 2))} (hσ : σ ≠ Finset.univ)
    {y : E} (hy : ∀ i, 0 < b.coord i y) :
    y ∉ affineSpan ℝ (range fun a : σ => b a) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hσ)
  intro hmem
  -- The barycentric coordinate `j` vanishes on the vertices of `σ`, hence on their affine span.
  have hle : affineSpan ℝ (range fun a : σ => b a) ≤
      (AffineSubspace.mk' (0 : ℝ) ⊥).comap (b.coord j) := by
    rw [affineSpan_le]
    rintro _ ⟨a, rfl⟩
    have hja : (a : Fin (n + 2)) ≠ j := fun h => hj (h ▸ a.property)
    simp [AffineSubspace.mem_mk', b.coord_apply_ne hja.symm]
  have := hle hmem
  simp only [AffineSubspace.mem_comap, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero,
    Submodule.mem_bot] at this
  exact (hy j).ne' this

variable {b}

/-- The frontier of the simplex spanned by `b` misses the origin, an interior point. -/
private theorem ne_zero_of_mem_frontier (h0 : (0 : E) ∈ interior (convexHull ℝ (range b))) {y : E}
    (hy : y ∈ frontier (convexHull ℝ (range b))) : y ≠ 0 := by
  rintro rfl
  exact hy.2 h0

/-- The radial projection of the boundary of the simplex spanned by `b` onto the unit sphere. -/
private def radialMap (h0 : (0 : E) ∈ interior (convexHull ℝ (range b)))
    (x : Realization (standardSuccSimplexBoundary n)) : sphere (0 : E) 1 :=
  ⟨NormedSpace.normalize (∑ j, x.val j • b j), mem_sphere_zero_iff_norm.mpr <|
    norm_normalize_eq_one_iff.mpr (ne_zero_of_mem_frontier h0 (sum_smul_mem_frontier b x))⟩

private theorem continuous_radialMap (h0 : (0 : E) ∈ interior (convexHull ℝ (range b))) :
    Continuous (radialMap h0) := by
  have hs : Continuous fun x : Realization (standardSuccSimplexBoundary n) =>
      ∑ j, x.val j • b j := by
    have hc (j : Fin (n + 2)) : Continuous fun x : Realization (standardSuccSimplexBoundary n) =>
        x.val j :=
      (continuous_apply j).comp (continuous_realization_coe _)
    fun_prop
  refine Continuous.subtype_mk ?_ _
  exact (hs.norm.inv₀ fun x => norm_ne_zero_iff.mpr
    (ne_zero_of_mem_frontier h0 (sum_smul_mem_frontier b x))).smul hs

/-- Two points of the frontier of a bounded convex neighbourhood of the origin on one open ray
from the origin are equal. -/
private theorem eq_of_sameRay (h0 : (0 : E) ∈ interior (convexHull ℝ (range b))) {y z : E}
    (hy : y ∈ frontier (convexHull ℝ (range b)))
    (hz : z ∈ frontier (convexHull ℝ (range b))) (h : SameRay ℝ y z) : y = z := by
  have hK : Convex ℝ (convexHull ℝ (range b)) := convex_convexHull ℝ _
  have hp : convexHull ℝ (range b) ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0
  obtain ⟨r₁, r₂, hr₁, hr₂, hyz⟩ :=
    h.exists_pos (ne_zero_of_mem_frontier h0 hy) (ne_zero_of_mem_frontier h0 hz)
  have key (w : E) (r : ℝ) (hr : 0 < r) (hw : w ∈ frontier (convexHull ℝ (range b))) :
      TauCeti.frontierRadialProjection (convexHull ℝ (range b)) 0 (r • w) = w := by
    have := TauCeti.frontierRadialProjection_add_smul (convexHull ℝ (range b)) 0 w hr
    rw [zero_add, zero_add] at this
    rw [this, TauCeti.frontierRadialProjection_eq_self_of_mem_frontier hK hp hw]
  rw [← key y r₁ hr₁ hy, hyz, key z r₂ hr₂ hz]

private theorem injective_radialMap (h0 : (0 : E) ∈ interior (convexHull ℝ (range b))) :
    Injective (radialMap h0) := by
  intro x y hxy
  have hfx := sum_smul_mem_frontier b x
  have hfy := sum_smul_mem_frontier b y
  have heq : ∑ j, x.val j • b j = ∑ j, y.val j • b j :=
    eq_of_sameRay h0 hfx hfy (SameRay.of_normalize_eq (congrArg Subtype.val hxy))
  refine injective_realization_coe _ (funext fun i => ?_)
  change x.val i = y.val i
  rw [← coord_sum_smul b x i, ← coord_sum_smul b y i, heq]

private theorem surjective_radialMap (h0 : (0 : E) ∈ interior (convexHull ℝ (range b))) :
    Surjective (radialMap h0) := by
  rintro ⟨u, hu⟩
  have hu0 : u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨u, hu⟩
  have hp : convexHull ℝ (range b) ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0
  have hb : Bornology.IsBounded (convexHull ℝ (range b)) :=
    ((finite_range b).isCompact_convexHull ℝ).isBounded
  -- The point where the ray through `u` leaves the simplex.
  set q := TauCeti.frontierRadialProjection (convexHull ℝ (range b)) 0 u
  have hq : q ∈ frontier (convexHull ℝ (range b)) :=
    TauCeti.frontierRadialProjection_mem_frontier hp hb hu0
  obtain ⟨hnonneg, i, hi⟩ := (mem_frontier_convexHull_iff b).mp hq
  -- The barycentric coordinates of `q` give a point of `|∂Δⁿ⁺¹|`.
  set w : Fin (n + 2) →₀ ℝ := Finsupp.equivFunOnFinite.symm fun j => b.coord j q
  have hw (j : Fin (n + 2)) : w j = b.coord j q := Finsupp.equivFunOnFinite_symm_apply_apply _ _
  have hwsum : w.sum (fun _ r => r) = 1 := by
    rw [Finsupp.sum_fintype w (fun _ r => r) fun _ => rfl]
    simp only [hw]
    exact b.sum_coord_apply_eq_one q
  have hwsupp : w.support ∈ standardSuccSimplexBoundary n := by
    refine mem_standardSuccSimplexBoundary_iff.mpr ⟨?_, ?_⟩
    · refine Finsupp.support_nonempty_iff.mpr fun hzero => ?_
      simp [hzero] at hwsum
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => ?_⟩
      have him : i ∈ w.support := heq ▸ Finset.mem_univ i
      exact Finsupp.mem_support_iff.mp him (by rw [hw, hi])
  have hwmem : w ∈ (standardGeometricComplex (standardSuccSimplexBoundary n)).space :=
    TauCeti.mem_standardGeometricComplex_space_iff.mpr
      ⟨fun j => by rw [hw]; exact hnonneg j, hwsum, hwsupp⟩
  refine ⟨⟨w, hwmem⟩, Subtype.ext ?_⟩
  have hwq : ∑ j, w j • b j = q := by
    simp only [hw]
    exact b.linear_combination_coord_eq_self q
  change NormedSpace.normalize (∑ j, w j • b j) = u
  rw [hwq]
  -- `q` is a positive multiple of `u`, so it has the same normalization.
  have hray : SameRay ℝ q u := by
    have hq' : q = (gauge ((0 + ·) ⁻¹' convexHull ℝ (range b)) (u - 0))⁻¹ • (u - 0) :=
      by simpa using TauCeti.frontierRadialProjection_sub (convexHull ℝ (range b)) 0 u
    rw [hq', sub_zero]
    exact SameRay.sameRay_nonneg_smul_left u (inv_nonneg.mpr (gauge_nonneg _))
  rw [(sameRay_iff_normalize_eq_of_ne (ne_zero_of_mem_frontier h0 hq) hu0).mp hray,
    normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp hu)]

/-- **Radial projection of a simplex boundary.** For an affine basis `b` of `E`, indexed by
`Fin (n + 2)`, whose convex hull has the origin in its interior, the radial projection of the
boundary of the simplex onto the unit sphere, read on the realization of `∂Δⁿ⁺¹`, is a
homeomorphism `|∂Δⁿ⁺¹| ≃ₜ Sⁿ`: a point with barycentric coordinates `x` is sent to the
normalization of `∑ i, x i • b i`. -/
def realizationBoundaryHomeomorphSphere (h0 : (0 : E) ∈ interior (convexHull ℝ (range b))) :
    Realization (standardSuccSimplexBoundary n) ≃ₜ sphere (0 : E) 1 :=
  (continuous_radialMap h0).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨injective_radialMap h0, surjective_radialMap h0⟩)

/-- The radial projection sends the point with barycentric coordinates `x` to the normalization
of `∑ i, x i • b i`. -/
@[simp]
theorem coe_realizationBoundaryHomeomorphSphere_apply
    (h0 : (0 : E) ∈ interior (convexHull ℝ (range b)))
    (x : Realization (standardSuccSimplexBoundary n)) :
    (realizationBoundaryHomeomorphSphere h0 x : E) = NormedSpace.normalize (∑ i, x.val i • b i) :=
  (rfl)

end Normed

section InnerProduct

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (finrank ℝ E = n + 1)]

/-- A map into the unit sphere is analytic on a set if its composite with the inclusion of the
sphere is. This is `ContMDiff.codRestrict_sphere` within a set. -/
private theorem contMDiffOn_sphere_of_contDiffOn_coe {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : F → sphere (0 : E) 1} {s : Set F}
    (hg : ContDiffOn ℝ ω (fun x => (g x : E)) s) : ContMDiffOn 𝓘(ℝ, F) (𝓡 n) ω g s := by
  rw [contMDiffOn_iff_target]
  refine ⟨Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hg.continuousOn, fun v => ?_⟩
  let U : _ ≃ₗᵢ[ℝ] _ :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere (-v))).repr
  have h : ContDiffOn ℝ ω U Set.univ := U.contDiff.contDiffOn
  have H₁ := (h.comp_inter contDiffOn_stereoToFun).contMDiffOn
  have H₂ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ω (fun x => (g x : E)) s := hg.contMDiffOn
  have hfxv (x : F) : g x = -v ↔ inner ℝ (g x : E) (-(v : E)) = 1 := by
    rw [Subtype.ext_iff, inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere (g x))
      ((norm_neg _).trans (norm_eq_of_mem_sphere v))]
    rfl
  refine (H₁.comp' H₂).congr_mono (fun x _ => rfl) fun x hx => ?_
  simp only [mem_inter_iff, mem_preimage, extChartAt_source, chartAt, ChartedSpace.chartAt,
    stereographic'_source, mem_compl_iff, mem_singleton_iff] at hx
  refine ⟨hx.1, fun h => hx.2 ((hfxv x).mpr ?_), trivial⟩
  rw [real_inner_comm]
  exact h

/-- If the derivative of `v ↦ v / ‖v‖` at `x ≠ 0` vanishes in the direction `h`, then `h` is a
multiple of `x`. -/
private theorem exists_eq_smul_of_fderiv_normalize_eq_zero {x h : E} (hx : x ≠ 0)
    (hh : fderiv ℝ NormedSpace.normalize x h = 0) : ∃ t : ℝ, h = t • x := by
  have hnorm : DifferentiableAt ℝ (fun v : E => ‖v‖) x :=
    (contDiffAt_norm ℝ hx).differentiableAt one_ne_zero
  have hN := (contDiffAt_normalize (n := 1) hx).differentiableAt one_ne_zero
  -- Differentiating `v = ‖v‖ • NormedSpace.normalize v` at `x`.
  have hprod : HasFDerivAt (fun v : E => ‖v‖ • NormedSpace.normalize v) _ x :=
    hnorm.hasFDerivAt.smul hN.hasFDerivAt
  have hid : (fun v : E => ‖v‖ • NormedSpace.normalize v) = id := funext norm_smul_normalize
  rw [hid] at hprod
  have h1 := congrArg (fun L : E →L[ℝ] E => L h) (hprod.unique (hasFDerivAt_id x))
  simp only [add_apply, smul_apply, hh, smul_zero, ContinuousLinearMap.smulRight_apply, zero_add,
    ContinuousLinearMap.id_apply] at h1
  refine ⟨fderiv ℝ (fun v : E => ‖v‖) x h * ‖x‖⁻¹, ?_⟩
  calc h = fderiv ℝ (fun v : E => ‖v‖) x h • NormedSpace.normalize x := h1.symm
    _ = _ := by rw [NormedSpace.normalize, smul_smul]

/-- On an affine subspace missing the origin, the derivative of `v ↦ v / ‖v‖` is injective along
the subspace: a direction of the subspace killed by it would be a multiple of the base point, so the
base point would be a direction and the origin would lie on the subspace. -/
private theorem eq_zero_of_fderiv_normalize_eq_zero {s : Set E} (hs : (0 : E) ∉ affineSpan ℝ s)
    {x h : E} (hx : x ∈ affineSpan ℝ s) (hh : h ∈ vectorSpan ℝ s)
    (hN : fderiv ℝ NormedSpace.normalize x h = 0) : h = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hs hx
  obtain ⟨t, rfl⟩ := exists_eq_smul_of_fderiv_normalize_eq_zero hx0 hN
  by_contra ht
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact ht (zero_smul ℝ x)
  refine hs ?_
  have hdir : -x ∈ (affineSpan ℝ s).direction := by
    rw [direction_affineSpan]
    have := (vectorSpan ℝ s).smul_mem (-t⁻¹) hh
    rwa [smul_smul, neg_mul, inv_mul_cancel₀ ht0, neg_one_smul] at this
  simpa using AffineSubspace.vadd_mem_of_mem_direction hdir hx

/-- A map `ρ` into the unit sphere which is `v ↦ v / ‖v‖` away from the origin has, at `x ≠ 0`, the
derivative of `v ↦ v / ‖v‖` once read in `E`: a direction it kills is killed by the latter. -/
private theorem fderiv_normalize_apply_eq_zero {ρ : E → sphere (0 : E) 1} {x h : E} (hx0 : x ≠ 0)
    (hρ : ∀ v : E, v ≠ 0 → (ρ v : E) = NormedSpace.normalize v)
    (hρx : MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) ρ x) (hh0 : mfderiv 𝓘(ℝ, E) (𝓡 n) ρ x h = 0) :
    fderiv ℝ NormedSpace.normalize x h = 0 := by
  have hcoe : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) (ρ x) :=
    (contMDiff_coe_sphere (m := 1) (n := n)).mdifferentiableAt one_ne_zero
  have heq : NormedSpace.normalize =ᶠ[𝓝 x] ((↑) : sphere (0 : E) 1 → E) ∘ ρ :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hx0) fun v hv => (hρ v hv).symm
  set A := mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) (ρ x)
  set B := mfderiv 𝓘(ℝ, E) (𝓡 n) ρ x
  have hcomp : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (((↑) : sphere (0 : E) 1 → E) ∘ ρ) x (A.comp B) :=
    hcoe.hasMFDerivAt.comp x hρx.hasMFDerivAt
  have hN : HasFDerivAt (((↑) : sphere (0 : E) 1 → E) ∘ ρ) (fderiv ℝ NormedSpace.normalize x) x :=
    ((contDiffAt_normalize (n := 1) hx0).differentiableAt one_ne_zero).hasFDerivAt
      |>.congr_of_eventuallyEq heq.symm
  refine (DFunLike.congr_fun (hasMFDerivAt_unique hcomp hN.hasMFDerivAt) h).symm.trans ?_
  exact (congrArg A hh0).trans (map_zero A)

/-- An affine basis whose convex hull has the origin in its interior, translated from any affine
basis by its centroid. -/
private theorem exists_zero_mem_interior [FiniteDimensional ℝ E] :
    ∃ b : AffineBasis (Fin (n + 2)) ℝ E, (0 : E) ∈ interior (convexHull ℝ (range b)) := by
  obtain ⟨b⟩ := exists_affineBasis_of_finiteDimensional (ι := Fin (n + 2)) (k := ℝ)
    (P := E) (by simp [(Fact.out : finrank ℝ E = n + 1)])
  refine ⟨-Finset.univ.centroid ℝ b +ᵥ b, ?_⟩
  simpa [convexHull_vadd, interior_vadd, range_add, Pi.vadd_def, mem_vadd_set_iff_neg_vadd_mem]
    using b.centroid_mem_interior_convexHull

variable {b : AffineBasis (Fin (n + 2)) ℝ E} (h0 : (0 : E) ∈ interior (convexHull ℝ (range b)))

/-- **Radially projected simplex boundaries are smooth triangulations.** For an affine basis `b` of
the `(n + 1)`-dimensional inner product space `E` whose convex hull has the origin in its interior,
the radial projection `|∂Δⁿ⁺¹| ≃ₜ Sⁿ` of the boundary of the simplex onto the unit sphere is an
analytic triangulation of the sphere: on every closed face it is analytic with injective
differential. -/
theorem isSmoothTriangulation_realizationBoundaryHomeomorphSphere :
    TauCeti.IsSmoothTriangulation (𝓡 n) ω (realizationBoundaryHomeomorphSphere h0) := by
  classical
  rw [TauCeti.isSmoothTriangulation_iff]
  intro σ
  have hpos : ∀ i, 0 < b.coord i 0 := by simpa [b.interior_convexHull] using h0
  have hσ : σ.val ≠ Finset.univ :=
    (mem_standardSuccSimplexBoundary_iff.mp σ.property).2.ne
  -- A total map into the sphere which is `v ↦ v / ‖v‖` away from the origin.
  let u₀ : sphere (0 : E) 1 :=
    realizationBoundaryHomeomorphSphere h0 (vertex (standardSuccSimplexBoundary n) 0)
  let ρ : E → sphere (0 : E) 1 := fun v =>
    if hv : v = 0 then u₀ else ⟨NormedSpace.normalize v, mem_sphere_zero_iff_norm.mpr
      (norm_normalize_eq_one_iff.mpr hv)⟩
  have hρ (v : E) (hv : v ≠ 0) : (ρ v : E) = NormedSpace.normalize v := by simp [ρ, hv]
  have hU : IsOpen {v : E | v ≠ 0} := isOpen_ne
  have hρsmooth : ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ω ρ {v : E | v ≠ 0} :=
    contMDiffOn_sphere_of_contDiffOn_coe (contDiffOn_normalize.congr fun v hv => hρ v hv)
  -- The vertices of the face, an affinely independent family whose affine span misses `0`.
  let p : σ.val → E := fun a => b a
  have hp : AffineIndependent ℝ p := b.ind.comp_embedding (Function.Embedding.subtype _)
  have h0span := notMem_affineSpan_of_ne_univ b hσ hpos
  have hhull : convexHull ℝ (range p) ⊆ {v : E | v ≠ 0} := fun v hv hv0 =>
    h0span (hv0 ▸ convexHull_subset_affineSpan _ hv)
  have hface : (realizationBoundaryHomeomorphSphere h0 ∘ faceInclusion _ σ) =
      fun y : StandardSimplex σ.val =>
        ρ (Fintype.linearCombination ℝ p fun a => y.val a) := by
    funext y
    have hsum : Fintype.linearCombination ℝ p (fun a => y.val a) =
        ∑ i, (faceInclusion _ σ y).val i • b i := by
      rw [Fintype.linearCombination_apply, faceInclusion_val]
      rw [Finset.sum_coe_sort σ.val fun i => y.val i • b i]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [Finsupp.notMem_support_iff.mp fun h => hi (StandardSimplex.support_subset y h),
        zero_smul]
    have hne : Fintype.linearCombination ℝ p (fun a => y.val a) ≠ 0 := by
      rw [hsum]
      exact ne_zero_of_mem_frontier h0 (sum_smul_mem_frontier b _)
    refine Subtype.ext ?_
    rw [comp_apply, coe_realizationBoundaryHomeomorphSphere_apply, hρ _ hne, hsum]
  rw [hface]
  refine TauCeti.isSimplexImmersion_comp_linearCombination hp (hρsmooth.mono hhull) fun x hx => ?_
  have hx0 : x ≠ 0 := hhull hx
  have hρx : MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) ρ x :=
    ((hρsmooth x hx0).contMDiffAt (hU.mem_nhds hx0)).mdifferentiableAt (by simp)
  refine ⟨mfderiv 𝓘(ℝ, E) (𝓡 n) ρ x, hρx.hasMFDerivAt.hasMFDerivWithinAt, fun h hh hh0 => ?_⟩
  exact eq_zero_of_fderiv_normalize_eq_zero h0span (convexHull_subset_affineSpan _ hx) hh
    (fderiv_normalize_apply_eq_zero hx0 hρ hρx hh0)

end InnerProduct

end AffineBasis

namespace TauCeti

/-- **Smooth triangulations of spheres.** The unit sphere of an `(n + 1)`-dimensional real inner
product space has an analytic triangulation by the boundary `∂Δⁿ⁺¹` of the standard
`(n + 1)`-simplex: the radial projection of the boundary of any simplex with the origin in its
interior. -/
theorem exists_isSmoothTriangulation_sphere {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = n + 1)] :
    ∃ f : Realization (standardSuccSimplexBoundary n) ≃ₜ sphere (0 : E) 1,
      IsSmoothTriangulation (𝓡 n) ω f := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  obtain ⟨b, h0⟩ := AffineBasis.exists_zero_mem_interior (n := n) (E := E)
  exact ⟨_, AffineBasis.isSmoothTriangulation_realizationBoundaryHomeomorphSphere h0⟩

end TauCeti
