/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Altitude
public import TauCeti.LinearAlgebra.AffineSpace.Simplex.AffineBasis
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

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

Two spanning simplices sharing a facet whose normals there are not opposite lie, near the centroid
of the facet, on the same side of it, so their open cells meet
(`Affine.Simplex.nonempty_interior_inter_of_inner_facetNormal_ne`). Hence two such simplices with
disjoint open cells, as two cells of a mesh across a common facet, have opposite normals on it
(`Affine.Simplex.facetNormal_eq_neg_of_disjoint_interior`).

If instead a simplex lies in another one of the same dimension and the centroid of one of its facets
lies in a facet of the larger one, then the whole facet does
(`Affine.Simplex.closedInterior_faceOpposite_subset_of_faceOppositeCentroid_mem`) and the two
facets have the same normal (`Affine.Simplex.facetNormal_eq_of_faceOppositeCentroid_mem`). This is
the relation of a cell of a refined mesh to the cell containing it.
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

/-- The signed distance from the facet opposite `vᵢ` of an affine combination of the vertices is
`-wᵢ hᵢ`, where `wᵢ` is the weight of `vᵢ`. The simplex need not span the space. -/
theorem inner_affineCombination_vsub_facetNormal {i : Fin (n + 1)} {p : P}
    (hp : p ∈ affineSpan ℝ (s.points '' {i}ᶜ)) {w : Fin (n + 1) → ℝ} (hw : ∑ j, w j = 1) :
    ⟪Finset.univ.affineCombination ℝ s.points w -ᵥ p, s.facetNormal i⟫ = -(w i * s.height i) := by
  rw [← Finset.sum_smul_vsub_const_eq_affineCombination_vsub _ _ _ _ hw, sum_inner,
    Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ i)).elim),
    real_inner_smul_left, s.inner_points_vsub_facetNormal hp, mul_neg]
  rw [real_inner_smul_left, s.inner_vsub_facetNormal_eq_zero (s.mem_affineSpan_image_iff.2 hj) hp,
    mul_zero]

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

/-- An affine map carrying the vertices of one simplex to those of another
scales the normal component of each vector parallel to the first simplex by the
ratio of corresponding heights. Neither simplex needs to span its ambient space. -/
theorem inner_linear_facetNormal_div_height {W Q : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [MetricSpace Q] [NormedAddTorsor W Q]
    (t : Simplex ℝ Q n) (f : P →ᵃ[ℝ] Q) (hf : ∀ j, f (s.points j) = t.points j)
    (i : Fin (n + 1)) {v : V} (hv : v ∈ vectorSpan ℝ (range s.points)) :
    ⟪f.linear v, t.facetNormal i⟫ / t.height i = ⟪v, s.facetNormal i⟫ / s.height i := by
  rw [vectorSpan_eq_span_vsub_set_left ℝ (mem_range_self i)] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hv
    rcases eq_or_ne j i with rfl | hji
    · simp
    rw [f.linear_apply_vsub, hf, hf,
      t.inner_points_vsub_facetNormal (t.mem_affineSpan_image_iff.mpr hji),
      s.inner_points_vsub_facetNormal (s.mem_affineSpan_image_iff.mpr hji)]
    simp [(s.height_pos i).ne', (t.height_pos i).ne']
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, inner_add_left, inner_add_left, add_div, add_div, hx, hy]
  | smul a x _ hx => rw [map_smul, real_inner_smul_left, real_inner_smul_left,
      mul_div_assoc, mul_div_assoc, hx]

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

/-- Near the centroid of the facet opposite `vᵢ`, the open cell is the open half-space
`{z | ⟪z - c, nᵢ⟫ < 0}` bounded by the facet, where `c` is that centroid. -/
theorem eventually_mem_interior_closedInterior_iff_faceOppositeCentroid (i : Fin (n + 1)) :
    ∀ᶠ z in 𝓝 (K.faceOppositeCentroid i),
      z ∈ interior K.closedInterior ↔ ⟪z - K.faceOppositeCentroid i, K.facetNormal i⟫ < 0 := by
  have hc := K.coord_affineBasis_faceOppositeCentroid hK i
  have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (NeZero.pos n))
  refine K.eventually_mem_interior_closedInterior_iff hK
    ((K.mem_closedInterior_faceOpposite_iff_coord hK i).2 ⟨fun j => ?_, by simp [hc]⟩)
    fun j hj => by simpa [hc, hj] using hpos
  rw [hc]
  split_ifs
  exacts [le_rfl, hpos.le]

end HalfSpace

section SharedFacet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K₁ K₂ : Simplex ℝ E n}
  {i₁ i₂ : Fin (n + 1)}

/-- **Simplices on one side of a common facet overlap.** If two spanning simplices share the facet
opposite `v₁` in the first and `v₂` in the second, and their facet normals there are not opposite,
then their open cells meet: near the centroid of the facet both are half-spaces bounded by it. -/
theorem nonempty_interior_inter_of_inner_facetNormal_ne
    (hK₁ : affineSpan ℝ (range K₁.points) = ⊤) (hK₂ : affineSpan ℝ (range K₂.points) = ⊤)
    (h : range (K₁.faceOpposite i₁).points = range (K₂.faceOpposite i₂).points)
    (hn : ⟪K₁.facetNormal i₁, K₂.facetNormal i₂⟫ ≠ -1) :
    (interior K₁.closedInterior ∩ interior K₂.closedInterior).Nonempty := by
  -- Near the centroid `w` of the common facet both open cells are open half-spaces.
  set w := K₁.faceOppositeCentroid i₁
  have hw : K₂.faceOppositeCentroid i₂ = w := (centroid_eq_of_range_eq h).symm
  have h₁ := K₁.eventually_mem_interior_closedInterior_iff_faceOppositeCentroid hK₁ i₁
  have h₂ := K₂.eventually_mem_interior_closedInterior_iff_faceOppositeCentroid hK₂ i₂
  rw [hw] at h₂
  -- Move from `w` against the sum of the two normals.
  set ν := K₁.facetNormal i₁ + K₂.facetNormal i₂
  have hc : 0 < 1 + ⟪K₁.facetNormal i₁, K₂.facetNormal i₂⟫ := by
    have := (neg_one_le_real_inner_of_norm_eq_one (K₁.norm_facetNormal i₁)
      (K₂.norm_facetNormal i₂)).lt_of_ne hn.symm
    linarith
  have hlim : Tendsto (fun t : ℝ => w - t • ν) (𝓝[>] 0) (𝓝 w) :=
    ((by fun_prop : Continuous fun t : ℝ => w - t • ν).tendsto' 0 w (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht₁, ht₂⟩, ht⟩ :=
    ((hlim.eventually (h₁.and h₂)).and self_mem_nhdsWithin).exists
  have hν₁ : ⟪ν, K₁.facetNormal i₁⟫ = 1 + ⟪K₁.facetNormal i₁, K₂.facetNormal i₂⟫ := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, norm_facetNormal, real_inner_comm]
    ring
  have hν₂ : ⟪ν, K₂.facetNormal i₂⟫ = 1 + ⟪K₁.facetNormal i₁, K₂.facetNormal i₂⟫ := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, norm_facetNormal]
    ring
  have hneg : ∀ m : E, ⟪ν, m⟫ = 1 + ⟪K₁.facetNormal i₁, K₂.facetNormal i₂⟫ →
      ⟪w - t • ν - w, m⟫ < 0 := fun m hm => by
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, hm, neg_neg_iff_pos]
    exact mul_pos ht hc
  exact ⟨_, ht₁.2 (hneg _ hν₁), ht₂.2 (hneg _ hν₂)⟩

/-- **Opposite normals of a common facet.** If two spanning simplices with disjoint open cells
share the facet opposite `v₁` in the first and `v₂` in the second, then their outward unit normals
on that facet are opposite. -/
theorem facetNormal_eq_neg_of_disjoint_interior
    (hK₁ : affineSpan ℝ (range K₁.points) = ⊤) (hK₂ : affineSpan ℝ (range K₂.points) = ⊤)
    (h : range (K₁.faceOpposite i₁).points = range (K₂.faceOpposite i₂).points)
    (hd : Disjoint (interior K₁.closedInterior) (interior K₂.closedInterior)) :
    K₂.facetNormal i₂ = -K₁.facetNormal i₁ := by
  have hn : ⟪K₁.facetNormal i₁, K₂.facetNormal i₂⟫ = -1 := by
    by_contra hn
    exact (nonempty_interior_inter_of_inner_facetNormal_ne hK₁ hK₂ h hn).not_disjoint hd
  rw [real_inner_comm, inner_eq_neg_one_iff_of_norm_eq_one (K₂.norm_facetNormal i₂)
    (K₁.norm_facetNormal i₁)] at hn
  exact hn

end SharedFacet

section NestedSimplices

variable {K K' : Simplex ℝ P n} {a b : Fin (n + 1)}

/-- If `K' ⊆ K` and the centroid of the facet of `K'` opposite `b` lies in the facet of `K` opposite
`a`, then so do the vertices of the facet of `K'`: their signed distances to the facet of `K` have
one sign and vanish in the mean. -/
private theorem points_mem_closedInterior_faceOpposite
    (h : K'.closedInterior ⊆ K.closedInterior)
    (hw : K'.faceOppositeCentroid b ∈ (K.faceOpposite a).closedInterior) {j : Fin (n + 1)}
    (hj : j ≠ b) : K'.points j ∈ (K.faceOpposite a).closedInterior := by
  have hwa := closedInterior_subset_affineSpan hw
  rw [range_faceOpposite_points] at hwa
  choose ω hω1 hω hωp using fun l ↦ h (K'.point_mem_closedInterior l)
  have hdist (l : Fin (n + 1)) : ⟪K'.points l -ᵥ K'.faceOppositeCentroid b, K.facetNormal a⟫ =
      -(ω l a * K.height a) := by
    rw [← hωp l, K.inner_affineCombination_vsub_facetNormal hwa (hω1 l)]
  have hn : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne n))
  have hsum : ∑ l ∈ ({b}ᶜ : Finset (Fin (n + 1))), (n : ℝ)⁻¹ * -(ω l a * K.height a) = 0 := by
    have h1 : ∑ _l ∈ ({b}ᶜ : Finset (Fin (n + 1))), (n : ℝ)⁻¹ = 1 := by
      simp [Finset.card_compl, NeZero.ne n]
    simp_rw [← hdist, ← real_inner_smul_left]
    rw [← sum_inner, Finset.sum_smul_vsub_const_eq_affineCombination_vsub _ _ _ _ h1,
      ← faceOppositeCentroid_eq_affineCombination, vsub_self, inner_zero_left]
  have h0 := (Finset.sum_eq_zero_iff_of_nonpos fun l _ ↦ mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.2 n.cast_nonneg)
      (neg_nonpos.2 (mul_nonneg (hω l a).1 (K.height_pos a).le))).1 hsum j (by simpa using hj)
  rw [mul_eq_zero, or_iff_right hn, neg_eq_zero, mul_eq_zero,
    or_iff_left (K.height_pos a).ne'] at h0
  rw [← hωp j, faceOpposite, K.affineCombination_mem_closedInterior_face_iff_nonneg _ (hω1 j)]
  exact ⟨fun l _ ↦ (hω j l).1, fun l hl ↦ by
    obtain rfl : l = a := by simpa using hl
    exact h0⟩

omit [NeZero n] in
/-- Nested simplices of the same dimension are parallel. -/
private theorem vectorSpan_range_points_eq (h : K'.closedInterior ⊆ K.closedInterior) :
    vectorSpan ℝ (range K'.points) = vectorSpan ℝ (range K.points) := by
  have := finite_vectorSpan_of_finite ℝ (finite_range K.points)
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [← direction_affineSpan, ← direction_affineSpan]
    exact AffineSubspace.direction_le (affineSpan_le.2 (range_subset_iff.2 fun j ↦
      closedInterior_subset_affineSpan (h (K'.point_mem_closedInterior j))))
  · rw [K'.independent.finrank_vectorSpan (Fintype.card_fin _),
      K.independent.finrank_vectorSpan (Fintype.card_fin _)]

/-- A facet normal is parallel to the simplex. -/
theorem facetNormal_mem_vectorSpan (i : Fin (n + 1)) :
    s.facetNormal i ∈ vectorSpan ℝ (range s.points) :=
  Submodule.smul_mem _ _ (vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
    (affineSpan_mono ℝ (image_subset_range _ _) (s.altitudeFoot_mem_affineSpan_image_compl i))
    (mem_affineSpan ℝ (mem_range_self i)))

/-- **Normals of nested simplices.** Let `K' ⊆ K` be simplices of the same dimension such that the
centroid of the facet of `K'` opposite its vertex `b` lies in the closed facet of `K` opposite `a`.
Then the two facets have the same outward unit normal. -/
theorem facetNormal_eq_of_faceOppositeCentroid_mem (h : K'.closedInterior ⊆ K.closedInterior)
    (hw : K'.faceOppositeCentroid b ∈ (K.faceOpposite a).closedInterior) :
    K'.facetNormal b = K.facetNormal a := by
  set w := K'.faceOppositeCentroid b
  set ν' := K'.facetNormal b
  set ν := K.facetNormal a
  have hwa := closedInterior_subset_affineSpan hw
  rw [range_faceOpposite_points] at hwa
  have hh := K'.height_pos b
  -- `K` lies on the inner side of its facet, and so does the vertex `b` of `K'`.
  set c := -⟪K'.points b -ᵥ w, ν⟫ / K'.height b
  have hc : 0 ≤ c := by
    obtain ⟨ω, hω1, hω, hωp⟩ := h (K'.point_mem_closedInterior b)
    refine div_nonneg (neg_nonneg.2 ?_) hh.le
    rw [← hωp, K.inner_affineCombination_vsub_facetNormal hwa hω1, neg_nonpos]
    exact mul_nonneg (hω a).1 (K.height_pos a).le
  -- On the vectors parallel to `K'` the two normals are proportional.
  have hinner {v : V} (hv : v ∈ vectorSpan ℝ (range K'.points)) : ⟪v, ν - c • ν'⟫ = 0 := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_range_self b)] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hv
      dsimp only
      rcases eq_or_ne j b with rfl | hj
      · simp
      have hja := closedInterior_subset_affineSpan (points_mem_closedInterior_faceOpposite h hw hj)
      rw [range_faceOpposite_points] at hja
      have h₁ := K.inner_vsub_facetNormal_eq_zero hja hwa
      have h₂ := K'.inner_points_vsub_facetNormal (K'.mem_affineSpan_image_iff.2 hj)
      rw [← neg_vsub_eq_vsub_rev, inner_neg_left, neg_inj] at h₂
      rw [inner_sub_right, real_inner_smul_right, h₂, div_mul_cancel₀ _ hh.ne',
        ← vsub_sub_vsub_cancel_right (K'.points j) _ w, inner_sub_left, h₁]
      ring
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul t x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  have hν : ν = c • ν' := sub_eq_zero.1 (inner_self_eq_zero.1 (hinner (Submodule.sub_mem _
    (vectorSpan_range_points_eq h ▸ K.facetNormal_mem_vectorSpan a) (Submodule.smul_mem _ c
      (K'.facetNormal_mem_vectorSpan b)))))
  have hc1 : c = 1 := by
    have := K.norm_facetNormal a
    rwa [show K.facetNormal a = _ from hν, norm_smul, K'.norm_facetNormal, mul_one,
      Real.norm_of_nonneg hc] at this
  rw [hν, hc1, one_smul]

/-- **Facets of nested simplices.** Let `K' ⊆ K` be simplices of the same dimension. If the centroid
of a facet of `K'` lies in a closed facet of `K`, then so does the whole closed facet of `K'`. -/
theorem closedInterior_faceOpposite_subset_of_faceOppositeCentroid_mem {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K K' : Simplex ℝ E n}
    (h : K'.closedInterior ⊆ K.closedInterior)
    (hw : K'.faceOppositeCentroid b ∈ (K.faceOpposite a).closedInterior) :
    (K'.faceOpposite b).closedInterior ⊆ (K.faceOpposite a).closedInterior := by
  rw [← (K'.faceOpposite b).convexHull_eq_closedInterior, range_faceOpposite_points]
  refine convexHull_min ?_ ((K.faceOpposite a).convexHull_eq_closedInterior ▸ convex_convexHull ℝ _)
  rintro _ ⟨j, hj, rfl⟩
  exact points_mem_closedInterior_faceOpposite h hw hj

end NestedSimplices

end Affine.Simplex
