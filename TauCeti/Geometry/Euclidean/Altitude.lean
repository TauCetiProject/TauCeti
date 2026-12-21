/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Altitude
public import TauCeti.LinearAlgebra.AffineSpace.Simplex.AffineBasis
import Mathlib.Analysis.Convex.Combination
import TauCeti.Analysis.Normed.Affine.Simplex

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
barycentric coordinates are positive, the open simplex is the half-space on which `⟪·, nᵢ⟫` is
smaller (`Affine.Simplex.eventually_mem_interior_closedInterior_iff`), and `nᵢ` is the normal of
its boundary in the divergence theorem.
-/

public section

open Metric Set Filter
open scoped Topology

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

section HalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (K : Simplex ℝ E n) (hK : affineSpan ℝ (range K.points) = ⊤)

include hK

/-- **The cell near a facet is a half-space.** Near a point `x` of the closed facet opposite `vᵢ`
whose other barycentric coordinates are positive, the open cell is the open half-space
`{z | ⟪z - x, nᵢ⟫ < 0}` bounded by the facet. -/
theorem eventually_mem_interior_closedInterior_iff {i : Fin (n + 1)} {x : E}
    (hx : x ∈ (K.faceOpposite i).closedInterior)
    (hxj : ∀ j, j ≠ i → 0 < (K.affineBasis hK).coord j x) :
    ∀ᶠ z in 𝓝 x, z ∈ interior K.closedInterior ↔ ⟪z - x, K.facetNormal i⟫ < 0 := by
  set b := K.affineBasis hK
  have : FiniteDimensional ℝ E := b.finiteDimensional
  have hxi : b.coord i x = 0 := K.coord_affineBasis_eq_zero_of_mem_closedInterior_faceOpposite hK hx
  -- The other barycentric coordinates stay positive near `x`.
  have hev : ∀ᶠ z in 𝓝 x, ∀ j, j ≠ i → 0 < b.coord j z := by
    refine eventually_all.2 fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · exact Eventually.of_forall fun _ h => absurd rfl h
    · filter_upwards [(continuous_barycentric_coord b j).continuousAt.eventually
        (lt_mem_nhds (hxj j hj))] with z hz _ using hz
  filter_upwards [hev] with z hz
  -- The `i`-th coordinate is the signed distance to the facet in units of the height.
  have hci : b.coord i z = -⟪z - x, K.facetNormal i⟫ / K.height i := by
    rw [K.coord_affineBasis_eq_inner hK] at hxi ⊢
    rw [div_eq_zero_iff, or_iff_left (K.height_pos i).ne'] at hxi
    rw [vsub_eq_sub] at hxi ⊢
    rw [show K.altitudeFoot i - z = (K.altitudeFoot i - x) - (z - x) by abel, inner_sub_left, hxi,
      zero_sub]
  rw [← K.convexHull_eq_closedInterior, ← K.coe_affineBasis hK, b.interior_convexHull,
    mem_ofPred_eq]
  refine ⟨fun h => ?_, fun h j => ?_⟩
  · have := h i
    rw [hci, div_pos_iff_of_pos_right (K.height_pos i), neg_pos] at this
    exact this
  · rcases eq_or_ne j i with rfl | hj
    · rw [hci, div_pos_iff_of_pos_right (K.height_pos j), neg_pos]
      exact h
    · exact hz j hj

/-- Near the centroid of a facet, the interior of a spanning simplex is the open
half-space on the inward side of that facet. -/
theorem eventually_mem_interior_closedInterior_iff_faceOppositeCentroid (i : Fin (n + 1)) :
    ∀ᶠ z in 𝓝 (K.faceOppositeCentroid i), z ∈ interior K.closedInterior ↔
      ⟪z - K.faceOppositeCentroid i, K.facetNormal i⟫ < 0 := by
  apply K.eventually_mem_interior_closedInterior_iff hK
  · rw [K.mem_closedInterior_faceOpposite_iff_coord hK]
    constructor
    · intro j
      rw [K.coord_faceOppositeCentroid hK]
      split <;> positivity
    · simp [K.coord_faceOppositeCentroid hK]
  · intro j hj
    rw [K.coord_faceOppositeCentroid hK, ite_eq_right hj]
    exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))

/-- Spanning simplices with disjoint interiors have opposite outward normals along a
shared facet. -/
theorem facetNormal_eq_neg_of_range_eq (L : Simplex ℝ E n)
    (hL : affineSpan ℝ (range L.points) = ⊤) (hdis : Disjoint K.interior L.interior)
    {a b : Fin (n + 1)}
    (hab : range (K.faceOpposite a).points = range (L.faceOpposite b).points) :
    K.facetNormal a = -L.facetNormal b := by
  have hc : K.faceOppositeCentroid a = L.faceOppositeCentroid b :=
    Affine.Simplex.centroid_eq_of_range_eq hab
  have hi := K.eventually_mem_interior_closedInterior_iff_faceOppositeCentroid hK a
  have hj := L.eventually_mem_interior_closedInterior_iff_faceOppositeCentroid hL b
  rw [← hc] at hj
  let x := K.faceOppositeCentroid a
  let u := K.facetNormal a
  let v := L.facetNormal b
  have hu : ‖u‖ = 1 := K.norm_facetNormal a
  have hv : ‖v‖ = 1 := L.norm_facetNormal b
  apply (inner_eq_neg_one_iff_of_norm_eq_one (𝕜 := ℝ) hu hv).mp
  symm
  refine (neg_one_le_real_inner_of_norm_eq_one hu hv).eq_or_lt.resolve_right fun h ↦ ?_
  -- Otherwise the direction -(u + v) enters both simplices at once.
  have ht : Tendsto (fun t : ℝ ↦ x - t • (u + v)) (𝓝[>] 0) (𝓝 x) := by
    have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := x)).sub (ht.smul_const (u + v))
  obtain ⟨t, hmem, ht0⟩ := ((ht.eventually (hi.and hj)).and self_mem_nhdsWithin).exists
  have hneg : -t * (1 + ⟪u, v⟫) < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos ht0) (by linarith)
  rw [← K.interior_closedInterior hK, ← L.interior_closedInterior hL] at hdis
  have hinner (p q : E) (hp : ‖p‖ = 1) :
      ⟪x - t • (p + q) - x, p⟫ = -t * (1 + ⟪p, q⟫) := by
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, inner_add_left]
    simp [hp, real_inner_comm p q]
  refine disjoint_left.mp hdis (hmem.1.mpr ?_) (hmem.2.mpr ?_)
  · rwa [hinner u v hu]
  · rw [add_comm u v, hinner v u hv, real_inner_comm u]
    exact hneg

end HalfSpace

end Affine.Simplex
