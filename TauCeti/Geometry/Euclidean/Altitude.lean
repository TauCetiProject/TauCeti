/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Altitude
public import TauCeti.LinearAlgebra.AffineSpace.Simplex.AffineBasis

/-!
# Heights and facet normals of a simplex

The height from a vertex of a simplex is the distance from that vertex to the affine span of the
opposite face, so it is at most the distance from the vertex to any point of that span
(`Affine.Simplex.height_le_dist_of_mem_affineSpan`), and in particular at most the length of every
edge at the vertex (`Affine.Simplex.height_le_dist`).

The unit vector along the altitude from the vertex `vᵢ` to its foot is the outward unit normal
`Affine.Simplex.facetNormal` of the facet opposite `vᵢ`. It is orthogonal to that facet
(`Affine.Simplex.inner_vsub_facetNormal_eq_zero`), and `vᵢ` lies at signed distance `-hᵢ` from the
facet in its direction (`Affine.Simplex.inner_points_vsub_facetNormal`). For a simplex spanning the
space, the `i`-th barycentric coordinate is the signed distance to the opposite facet in units of
the height, `λᵢ(x) = ⟪aᵢ - x, nᵢ⟫ / hᵢ` with `aᵢ` the foot of the altitude
(`Affine.Simplex.coord_affineBasis_eq_inner`). So near a point of the facet where the other
barycentric coordinates are positive, the simplex is the half-space on which `⟪·, nᵢ⟫` is smaller,
and `nᵢ` is the normal of its boundary in the divergence theorem.
-/

public section

open Metric Set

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

/-- The height from a vertex is the length of the altitude vector from the vertex to its foot. -/
theorem norm_altitudeFoot_vsub_points (i : Fin (n + 1)) :
    ‖s.altitudeFoot i -ᵥ s.points i‖ = s.height i := by
  rw [height, dist_comm, dist_eq_norm_vsub V]

open scoped RealInnerProductSpace

/-- The outward unit normal of the facet of a simplex opposite the vertex `vᵢ`: the unit vector
along the altitude from `vᵢ`, pointing from `vᵢ` towards its foot on the facet. -/
noncomputable def facetNormal (i : Fin (n + 1)) : V :=
  (s.height i)⁻¹ • (s.altitudeFoot i -ᵥ s.points i)

theorem facetNormal_def (i : Fin (n + 1)) :
    s.facetNormal i = (s.height i)⁻¹ • (s.altitudeFoot i -ᵥ s.points i) :=
  (rfl)

/-- The facet normal is a unit vector. -/
@[simp]
theorem norm_facetNormal (i : Fin (n + 1)) : ‖s.facetNormal i‖ = 1 := by
  rw [facetNormal, norm_smul, norm_inv, Real.norm_of_nonneg (s.height_pos i).le,
    norm_altitudeFoot_vsub_points, inv_mul_cancel₀ (s.height_pos i).ne']

/-- The facet normal is orthogonal to the facet: it is orthogonal to the difference of any two
points of the affine span of the opposite face. -/
theorem inner_vsub_facetNormal_eq_zero {i : Fin (n + 1)} {p q : P}
    (hp : p ∈ affineSpan ℝ (s.points '' {i}ᶜ)) (hq : q ∈ affineSpan ℝ (s.points '' {i}ᶜ)) :
    ⟪p -ᵥ q, s.facetNormal i⟫ = 0 := by
  rw [facetNormal, inner_smul_right, ← neg_vsub_eq_vsub_rev (s.points i), inner_neg_right,
    mul_eq_zero, neg_eq_zero]
  refine Or.inr (Submodule.inner_right_of_mem_orthogonal (K := vectorSpan ℝ (s.points '' {i}ᶜ))
    (vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hp hq) ?_)
  rw [← direction_affineSpan, ← range_faceOpposite_points]
  exact EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal _ _

/-- The facet normal points away from the opposite vertex: the vertex `vᵢ` lies at signed distance
`-hᵢ` from the facet opposite it, measured along the facet normal. -/
theorem inner_points_vsub_facetNormal {i : Fin (n + 1)} {p : P}
    (hp : p ∈ affineSpan ℝ (s.points '' {i}ᶜ)) :
    ⟪s.points i -ᵥ p, s.facetNormal i⟫ = -s.height i := by
  have h0 := s.inner_vsub_facetNormal_eq_zero (s.altitudeFoot_mem_affineSpan_image_compl i) hp
  rw [← vsub_add_vsub_cancel (s.points i) (s.altitudeFoot i) p, inner_add_left, h0, add_zero,
    facetNormal, inner_smul_right, ← neg_vsub_eq_vsub_rev, inner_neg_left,
    real_inner_self_eq_norm_sq, norm_altitudeFoot_vsub_points]
  have := (s.height_pos i).ne'
  field_simp

/-- **Barycentric coordinates as signed distances.** For a simplex spanning the space, the `i`-th
barycentric coordinate of `x` is its signed distance from the facet opposite `vᵢ`, measured
against the facet normal, in units of the height `hᵢ`. -/
theorem coord_affineBasis_eq_inner (hs : affineSpan ℝ (range s.points) = ⊤) (i : Fin (n + 1))
    (x : P) :
    (s.affineBasis hs).coord i x = ⟪s.altitudeFoot i -ᵥ x, s.facetNormal i⟫ / s.height i := by
  -- Both sides are affine in `x` and agree at the vertices.
  let g : P →ᵃ[ℝ] ℝ := (s.height i)⁻¹ • (innerₛₗ ℝ (s.facetNormal i)).toAffineMap.comp
    (AffineMap.const ℝ P (s.altitudeFoot i) -ᵥ AffineMap.id ℝ P)
  have hg (x : P) : g x = ⟪s.altitudeFoot i -ᵥ x, s.facetNormal i⟫ / s.height i := by
    simp [g, real_inner_comm, div_eq_inv_mul]
  rw [← hg]
  congr 1
  refine AffineMap.ext_on hs ?_
  rintro - ⟨j, rfl⟩
  conv_lhs => rw [← s.coe_affineBasis hs]
  rw [hg]
  rcases eq_or_ne j i with rfl | hji
  · rw [AffineBasis.coord_apply_eq, ← neg_vsub_eq_vsub_rev, inner_neg_left,
      s.inner_points_vsub_facetNormal (s.altitudeFoot_mem_affineSpan_image_compl j), neg_neg,
      div_self (s.height_pos j).ne']
  · rw [AffineBasis.coord_apply_ne _ hji.symm, ← neg_vsub_eq_vsub_rev, inner_neg_left,
      s.inner_vsub_facetNormal_eq_zero (s.mem_affineSpan_image_iff.2 hji)
        (s.altitudeFoot_mem_affineSpan_image_compl i), neg_zero, zero_div]

end Affine.Simplex
