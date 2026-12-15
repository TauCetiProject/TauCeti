/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Altitude
public import TauCeti.LinearAlgebra.AffineSpace.Simplex.AffineBasis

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
  have hx : x -ᵥ s.altitudeFoot i = ∑ j, b.coord j x • (s.points j -ᵥ s.altitudeFoot i) := by
    conv_lhs => rw [← b.affineCombination_coord_eq_self x, coe_affineBasis,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
        (b.sum_coord_apply_eq_one x) (s.altitudeFoot i), vadd_vsub]
    exact Finset.weightedVSubOfPoint_apply _ _ _ _
  -- Expanding `x` in the vertices, only the vertex `vᵢ` contributes to the inner product.
  have hinner : ⟪x -ᵥ s.altitudeFoot i, s.points i -ᵥ s.altitudeFoot i⟫ =
      b.coord i x * s.height i ^ 2 := by
    rw [hx, sum_inner, Finset.sum_eq_single i (fun j _ hj ↦ by
      rw [real_inner_smul_left, s.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hj.symm,
        mul_zero]) (by simp), real_inner_smul_left, real_inner_self_eq_norm_sq,
      ← dist_eq_norm_vsub, height]
  have hh := (s.height_pos i).ne'
  rw [facetNormal_def, real_inner_smul_right, ← neg_vsub_eq_vsub_rev x,
    ← neg_vsub_eq_vsub_rev (s.points i), inner_neg_neg, hinner]
  field_simp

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
  have hii : ⟪s.facetNormal i, s.facetNormal i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_facetNormal, one_pow]
  have hjj : ⟪s.facetNormal j, s.facetNormal j⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_facetNormal, one_pow]
  rw [LinearIndependent.pair_iff]
  intro a b hab
  -- Pairing `a νᵢ + b νⱼ = 0` with `νᵢ` and with `νⱼ` gives `a + b c = 0` and `a c + b = 0`.
  have h1 := congrArg (⟪s.facetNormal i, ·⟫) hab
  have h2 := congrArg (⟪s.facetNormal j, ·⟫) hab
  simp only [inner_add_right, real_inner_smul_right, hii, hjj, inner_zero_right,
    real_inner_comm (s.facetNormal i) (s.facetNormal j)] at h1 h2
  have hc2 : ⟪s.facetNormal i, s.facetNormal j⟫ ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ⟪s.facetNormal i, s.facetNormal j⟫]
  have hb : b * (1 - ⟪s.facetNormal i, s.facetNormal j⟫ ^ 2) = 0 := by
    linear_combination h2 - ⟪s.facetNormal i, s.facetNormal j⟫ * h1
  rw [mul_eq_zero, sub_eq_zero] at hb
  have hb : b = 0 := hb.resolve_right hc2.ne'
  exact ⟨by simpa [hb] using h1, hb⟩

end Affine.Simplex
