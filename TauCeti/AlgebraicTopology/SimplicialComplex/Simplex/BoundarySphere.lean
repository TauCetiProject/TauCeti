/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.Analysis.Convex.Radial.Projection
import TauCeti.Analysis.Normed.Affine.Simplex

/-!
# The realization of a simplex boundary

The geometric realization of the boundary of the standard `(n + 1)`-simplex is
homeomorphic to the unit `n`-sphere. The same identification applies to a boundary on
any `n + 2` vertices inside an ambient weak realization, supplying spherical link models
without adjoining unused vertices.

The homeomorphism is a radial projection. Let `b` be an affine basis of a real normed space `E`,
indexed by `Fin (n + 2)`, whose convex hull, a full-dimensional simplex, has the origin in its
interior. A point of the realization of `∂Δⁿ⁺¹` has barycentric coordinates `x`, and
`∑ i, x i • b i` is the corresponding point on the frontier of the simplex. Each open ray from the
origin meets this frontier exactly once, so projecting it onto the unit sphere is a continuous
bijection from a compact space, hence a homeomorphism `|∂Δⁿ⁺¹| ≃ₜ Sⁿ`
(`AffineBasis.realizationBoundaryHomeomorphSphere`). Applied to an affine basis of
`EuclideanSpace ℝ (Fin (n + 1))` translated by its centroid, it gives the homeomorphism onto the
standard unit sphere.

The simplex-boundary model follows Rourke--Sanderson, *Introduction to Piecewise-Linear
Topology*, Chapter 2.

## Main definitions

* `AbstractSimplicialComplex.standardSuccSimplexBoundary`: the boundary complex of the standard
  `(n + 1)`-simplex, with vertex type `Fin (n + 2)`.
* `AffineBasis.realizationBoundaryHomeomorphSphere`: the radial projection `|∂Δⁿ⁺¹| ≃ₜ Sⁿ` of the
  boundary of the simplex spanned by an affine basis with the origin in its interior; it sends a
  point with barycentric coordinates `x` to the normalization of `∑ i, x i • b i`
  (`AffineBasis.coe_realizationBoundaryHomeomorphSphere_apply`).
* `AbstractSimplicialComplex.realizationStandardSuccSimplexBoundaryHomeomorphSphere`: its
  realization is homeomorphic to the unit sphere in `EuclideanSpace ℝ (Fin (n + 1))`.
-/

public section

noncomputable section

open Bornology Function Metric Set Topology TauCeti.SetLike AbstractSimplicialComplex

namespace AffineBasis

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

/-- The point `∑ i, x i • b i` with barycentric coordinates `x` in `|∂Δⁿ⁺¹|` lies on the frontier
of the simplex spanned by `b`. -/
theorem sum_smul_mem_frontier_convexHull (x : Realization (standardSuccSimplexBoundary n)) :
    ∑ j, x.val j • b j ∈ frontier (convexHull ℝ (range b)) := by
  rw [mem_frontier_convexHull_iff]
  simp only [coord_sum_smul]
  refine ⟨Realization.nonneg _ x, ?_⟩
  have hsupp := (mem_standardSuccSimplexBoundary_iff.mp (support_mem _ x)).2
  obtain ⟨i, -, hi⟩ := Finset.exists_of_ssubset hsupp
  exact ⟨i, Finsupp.notMem_support_iff.mp hi⟩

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
    NormedSpace.norm_normalize_eq_one_iff.mpr
      (ne_zero_of_mem_frontier h0 (sum_smul_mem_frontier_convexHull b x))⟩

private theorem coe_radialMap (h0 : (0 : E) ∈ interior (convexHull ℝ (range b)))
    (x : Realization (standardSuccSimplexBoundary n)) :
    (radialMap h0 x : E) = NormedSpace.normalize (∑ j, x.val j • b j) :=
  (rfl)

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
    (ne_zero_of_mem_frontier h0 (sum_smul_mem_frontier_convexHull b x))).smul hs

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
  have hfx := sum_smul_mem_frontier_convexHull b x
  have hfy := sum_smul_mem_frontier_convexHull b y
  have heq : ∑ j, x.val j • b j = ∑ j, y.val j • b j :=
    eq_of_sameRay h0 hfx hfy (NormedSpace.SameRay.of_normalize_eq (congrArg Subtype.val hxy))
  refine injective_realization_coe _ (funext fun i => ?_)
  change x.val i = y.val i
  rw [← coord_sum_smul b x i, ← coord_sum_smul b y i, heq]

private theorem surjective_radialMap (h0 : (0 : E) ∈ interior (convexHull ℝ (range b))) :
    Surjective (radialMap h0) := by
  rintro ⟨u, hu⟩
  have hu0 : u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨u, hu⟩
  have hp : convexHull ℝ (range b) ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0
  have hb : IsBounded (convexHull ℝ (range b)) :=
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
  rw [coe_radialMap]
  dsimp only
  rw [hwq]
  -- `q` is a positive multiple of `u`, so it has the same normalization.
  have hray : SameRay ℝ q u := by
    have hq' : q = (gauge ((0 + ·) ⁻¹' convexHull ℝ (range b)) (u - 0))⁻¹ • (u - 0) :=
      by simpa using TauCeti.frontierRadialProjection_sub (convexHull ℝ (range b)) 0 u
    rw [hq', sub_zero]
    exact SameRay.sameRay_nonneg_smul_left u (inv_nonneg.mpr (gauge_nonneg _))
  rw [(NormedSpace.sameRay_iff_normalize_eq_of_ne (ne_zero_of_mem_frontier h0 hq) hu0).mp hray,
    NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp hu)]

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
  coe_radialMap h0 x

end AffineBasis

namespace AbstractSimplicialComplex

/-- The realization of the boundary of the standard `(n + 1)`-simplex is homeomorphic to the
unit `n`-sphere in `EuclideanSpace ℝ (Fin (n + 1))`, by radially projecting the boundary of a
simplex with the origin in its interior. -/
noncomputable def realizationStandardSuccSimplexBoundaryHomeomorphSphere (n : ℕ) :
    Realization (standardSuccSimplexBoundary n) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  AffineBasis.realizationBoundaryHomeomorphSphere
    (AffineBasis.exists_mem_interior_convexHull (ι := Fin (n + 2)) (by simp) 0).choose_spec

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

open AbstractSimplicialComplex

/-- The polyhedron of a simplex boundary with `n + 2` vertices is an `n`-sphere, inside
any ambient weak realization containing that boundary. The ambient vertex type may be infinite. -/
theorem nonempty_homeomorph_simplexBoundary_sphere {ι : Type*}
    {A : AbstractSimplicialComplex ι} {V : Finset ι} {n : ℕ}
    (hV : V.card = n + 2) (hA : simplexBoundary V ≤ A.toPreAbstractSimplicialComplex) :
    Nonempty ({x : Realization A // x.val.support ∈ simplexBoundary V} ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  classical
  let P := simplexBoundary (Finset.univ : Finset (Fin (n + 2)))
  have hP : P = (standardSuccSimplexBoundary n).toPreAbstractSimplicialComplex :=
    (standardSuccSimplexBoundary_toPreAbstractSimplicialComplex n).symm
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_eq_finset (α := Fin (n + 2)) (s := V)
    (by simpa using hV.symm)
  let r := (P.realizationRelabelingHomeomorph (R := simplexBoundary V) f
    (by rw [map_simplexBoundary, ← Finset.map_eq_image, hf]) hP hA).symm
  exact ⟨r.trans (realizationStandardSuccSimplexBoundaryHomeomorphSphere n)⟩

end PreAbstractSimplicialComplex
