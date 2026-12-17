/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Altitude
public import TauCeti.LinearAlgebra.AffineSpace.Simplex.AffineBasis
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Euclidean.SignedDist
import TauCeti.Analysis.InnerProductSpace.Gram.Pair

/-!
# Heights of a simplex

The height from a vertex of a simplex is the distance from that vertex to the affine span of the
opposite face, so it is at most the distance from the vertex to any point of that span
(`Affine.Simplex.height_le_dist_of_mem_affineSpan`), and in particular at most the length of every
edge at the vertex (`Affine.Simplex.height_le_dist`).

The facet normal `Affine.Simplex.facetNormal` at a vertex is the unit vector from the vertex to the
foot of its altitude; it is orthogonal to the opposite facet and points out of the simplex there.
For a simplex spanning the space, the barycentric coordinate at the vertex is the distance to the
opposite facet's span measured along this normal, divided by the height
(`Affine.Simplex.coord_affineBasis_eq_inner_facetNormal`), and the normals of two distinct facets
of a simplex of dimension at least two are linearly independent
(`Affine.Simplex.linearIndependent_facetNormal_pair`). The facet normals of a segment `[v₀, v₁]` are
`±(v₁ - v₀) / dist v₀ v₁` (`Affine.Simplex.facetNormal_zero`, `Affine.Simplex.facetNormal_one`).
Near a point on exactly one closed facet of a full-dimensional simplex, the open simplex agrees
with the open half-space on the inward side of that facet
(`Affine.Simplex.eventually_mem_interior_closedInterior_iff_inner_facetNormal_lt`).
-/

public section

open Metric Set
open scoped RealInnerProductSpace

namespace Affine.Simplex

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] {n : ℕ} [NeZero n] (s : Simplex ℝ P n)

/-- The height from a vertex of a simplex is at most the distance from that vertex to any point
of the affine span of the opposite face. -/
theorem height_le_dist_of_mem_affineSpan {i : Fin (n + 1)} {p : P}
    (hp : p ∈ affineSpan ℝ (range (s.faceOpposite i).points)) :
    s.height i ≤ dist (s.points i) p := by
  rw [height, altitudeFoot, orthogonalProjectionSpan,
    EuclideanGeometry.dist_orthogonalProjection_eq_infDist]
  exact infDist_le_dist_of_mem hp

/-- The height from a vertex of a simplex is at most the length of every edge at that vertex. -/
theorem height_le_dist {i j : Fin (n + 1)} (hij : i ≠ j) :
    s.height i ≤ dist (s.points i) (s.points j) :=
  s.height_le_dist_of_mem_affineSpan <| by
    rw [range_faceOpposite_points, s.mem_affineSpan_image_iff]
    exact hij.symm

/-- The outward unit normal of the facet opposite the vertex `vᵢ`: the unit vector from `vᵢ` to
the foot of its altitude. -/
noncomputable def facetNormal (i : Fin (n + 1)) : V :=
  (s.height i)⁻¹ • (s.altitudeFoot i -ᵥ s.points i)

/-- The facet normal at `vᵢ`, unfolded. -/
theorem facetNormal_def (i : Fin (n + 1)) :
    s.facetNormal i = (s.height i)⁻¹ • (s.altitudeFoot i -ᵥ s.points i) :=
  (rfl)

/-- Relabelling the vertices relabels the facet normals. -/
@[simp]
theorem facetNormal_reindex {m : ℕ} [NeZero m] (e : Fin (n + 1) ≃ Fin (m + 1)) :
    (s.reindex e).facetNormal = s.facetNormal ∘ e.symm := by
  funext i
  simp [facetNormal_def]

/-- An affine isometry carries facet normals to facet normals by its linear part. -/
@[simp]
theorem facetNormal_map {V₂ P₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    [MetricSpace P₂] [NormedAddTorsor V₂ P₂] (f : P →ᵃⁱ[ℝ] P₂) (i : Fin (n + 1)) :
    (s.map f.toAffineMap f.injective).facetNormal i = f.linearIsometry (s.facetNormal i) := by
  simp [facetNormal_def, f.map_vsub]

/-- Displacements within the affine span of the opposite facet are orthogonal to its normal. -/
theorem inner_vsub_facetNormal_eq_zero {i : Fin (n + 1)} {x y : P}
    (hx : x ∈ affineSpan ℝ (range (s.faceOpposite i).points))
    (hy : y ∈ affineSpan ℝ (range (s.faceOpposite i).points)) :
    ⟪x -ᵥ y, s.facetNormal i⟫ = 0 := by
  rw [facetNormal_def, real_inner_smul_right]
  exact mul_eq_zero_of_right _ (Submodule.inner_right_of_mem_orthogonal
    (AffineSubspace.vsub_mem_direction hx hy)
    (EuclideanGeometry.orthogonalProjection_vsub_mem_direction_orthogonal _ _))

/-- The facet normal is a unit vector. -/
@[simp]
theorem norm_facetNormal (i : Fin (n + 1)) : ‖s.facetNormal i‖ = 1 := by
  rw [facetNormal_def, norm_smul, norm_inv, Real.norm_of_nonneg (s.height_pos i).le,
    ← dist_eq_norm_vsub', ← height, inv_mul_cancel₀ (s.height_pos i).ne']

/-- The facet normal of a segment `[v₀, v₁]` at `v₀` is the unit vector from `v₀` to `v₁`: the
outward normal at the endpoint `v₁`. -/
theorem facetNormal_zero (s : Simplex ℝ P 1) :
    s.facetNormal 0 = (dist (s.points 0) (s.points 1))⁻¹ • (s.points 1 -ᵥ s.points 0) := by
  simp [facetNormal_def]

/-- The facet normal of a segment `[v₀, v₁]` at `v₁` is the unit vector from `v₁` to `v₀`: the
outward normal at the endpoint `v₀`. -/
theorem facetNormal_one (s : Simplex ℝ P 1) :
    s.facetNormal 1 = (dist (s.points 0) (s.points 1))⁻¹ • (s.points 0 -ᵥ s.points 1) := by
  simp [facetNormal_def]

/-- The barycentric coordinate at the vertex `vᵢ` of a simplex spanning the space is the signed
distance to the affine span of the opposite facet, measured along the facet normal, divided by
the height. -/
theorem coord_affineBasis_eq_inner_facetNormal (hs : affineSpan ℝ (range s.points) = ⊤)
    (i : Fin (n + 1)) (x : P) :
    (s.affineBasis hs).coord i x = ⟪s.altitudeFoot i -ᵥ x, s.facetNormal i⟫ / s.height i := by
  set b := s.affineBasis hs
  have h := s.signedInfDist_affineCombination i (b.sum_coord_apply_eq_one x)
  rw [← s.coe_affineBasis hs, b.affineCombination_coord_eq_self, signedInfDist,
    AffineSubspace.signedInfDist_eq_signedDist_of_mem (s.altitudeFoot_mem_affineSpan_image_compl i),
    signedDist_apply_apply, coe_affineBasis] at h
  have hp : (EuclideanGeometry.orthogonalProjection (affineSpan ℝ (s.points '' {i}ᶜ))
      (s.points i) : P) = s.altitudeFoot i := by
    simp [altitudeFoot, orthogonalProjectionSpan]
  have hn : ‖s.points i -ᵥ s.altitudeFoot i‖ = s.height i := (dist_eq_norm_vsub V _ _).symm
  rw [← altitudeFoot, hn, hp, NormedSpace.normalize, hn, real_inner_comm] at h
  rw [eq_div_iff (s.height_pos i).ne', facetNormal_def, ← neg_vsub_eq_vsub_rev x,
    ← neg_vsub_eq_vsub_rev (s.points i), smul_neg, inner_neg_neg, h]

/-- The inner product of a displacement with the facet normal at `vᵢ` is the height times the
decrease of the barycentric coordinate at `vᵢ`. -/
theorem inner_vsub_facetNormal (hs : affineSpan ℝ (range s.points) = ⊤) (i : Fin (n + 1))
    (x y : P) :
    ⟪x -ᵥ y, s.facetNormal i⟫ =
      s.height i * ((s.affineBasis hs).coord i y - (s.affineBasis hs).coord i x) := by
  rw [s.coord_affineBasis_eq_inner_facetNormal hs, s.coord_affineBasis_eq_inner_facetNormal hs,
    ← sub_div, ← inner_sub_left, vsub_sub_vsub_cancel_left,
    mul_div_cancel₀ _ (s.height_pos i).ne']

/-- In a simplex of dimension at least two, the normals of two distinct facets are linearly
independent. -/
theorem linearIndependent_facetNormal_pair [Nat.AtLeastTwo n] {i j : Fin (n + 1)} (hij : i ≠ j) :
    LinearIndependent ℝ ![s.facetNormal i, s.facetNormal j] := by
  have hc : |⟪s.facetNormal i, s.facetNormal j⟫| < 1 := by
    convert s.abs_inner_vsub_altitudeFoot_div_lt_one hij using 2
    rw [facetNormal_def, facetNormal_def, real_inner_smul_left, real_inner_smul_right,
      ← neg_vsub_eq_vsub_rev (s.points i), ← neg_vsub_eq_vsub_rev (s.points j), inner_neg_neg]
    ring
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ), Matrix.real_det_gram_fin_two,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_facetNormal, norm_facetNormal,
    one_pow, one_mul]
  exact (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 hc)).ne'

open Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- For a simplex spanning the space, near a point `x` of the closed facet opposite `vᵢ` that lies
on no other closed facet, the open simplex is the open half-space `{z | ⟪z - x, νᵢ⟫ < 0}`, where
`νᵢ` is the facet normal. -/
theorem eventually_mem_interior_closedInterior_iff_inner_facetNormal_lt {n : ℕ}
    (K : Simplex ℝ F (n + 1)) (hs : affineSpan ℝ (range K.points) = ⊤) {i : Fin (n + 2)}
    {x : F} (hx : x ∈ (K.faceOpposite i).closedInterior)
    (hxj : ∀ j ≠ i, x ∉ (K.faceOpposite j).closedInterior) :
    ∀ᶠ z in 𝓝 x, z ∈ interior K.closedInterior ↔ ⟪z - x, K.facetNormal i⟫ < 0 := by
  set b := K.affineBasis hs
  have : FiniteDimensional ℝ F := b.finiteDimensional
  have hΩ : interior K.closedInterior = {z | ∀ k, 0 < b.coord k z} := by
    rw [← convexHull_eq_closedInterior, ← K.coe_affineBasis hs]
    exact b.interior_convexHull
  obtain ⟨hnonneg, hxi⟩ := (K.mem_closedInterior_faceOpposite_iff hs i).1 hx
  -- The coordinates at the other vertices are positive at `x`, hence near `x`.
  have hpos : ∀ j ≠ i, 0 < b.coord j x := fun j hj ↦ (hnonneg j).lt_of_ne' fun h0 ↦
    hxj j hj ((K.mem_closedInterior_faceOpposite_iff hs j).2 ⟨hnonneg, h0⟩)
  have hev : ∀ᶠ z in 𝓝 x, ∀ j ≠ i, 0 < b.coord j z := eventually_all.2 fun j ↦ by
    by_cases hj : j = i
    · exact .of_forall fun _ h ↦ absurd hj h
    · exact ((b.coord j).continuous_of_finiteDimensional.continuousAt.eventually
        (lt_mem_nhds (hpos j hj))).mono fun _ h _ ↦ h
  filter_upwards [hev] with z hz
  rw [hΩ, mem_ofPred_eq, ← vsub_eq_sub, K.inner_vsub_facetNormal hs, hxi, zero_sub, mul_neg,
    neg_lt_zero, mul_pos_iff_of_pos_left (K.height_pos i)]
  refine ⟨fun h ↦ h i, fun h k ↦ ?_⟩
  rcases eq_or_ne k i with rfl | hk
  · exact h
  · exact hz k hk

end Affine.Simplex
