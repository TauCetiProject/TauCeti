/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Incenter.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# The inscribed ball of a simplex

The insphere of a simplex is tangent to the affine spans of all its facets, from the inside
(`Affine.Simplex.signedInfDist_incenter`), so a point closer to the incenter than the inradius
has positive signed distance to every facet (`Affine.Simplex.signedInfDist_pos_of_mem_ball`).
This file draws the metric consequences: every point of
the affine span of the simplex lying in the open ball about the incenter with radius the inradius
is a point of the open simplex
(`Affine.Simplex.ball_incenter_inradius_inter_affineSpan_subset_interior`). For a simplex spanning
the whole space, the open ball itself lies in the open simplex
(`Affine.Simplex.ball_incenter_inradius_subset_interior`).

The inradius `r` and the heights `hᵢ` of a simplex of positive dimension satisfy
`r⁻¹ = ∑ᵢ hᵢ⁻¹` (`Affine.Simplex.inv_inradius_eq_sum_inv_height`), and every height is at least
`2 r` (`Affine.Simplex.two_mul_inradius_le_height`), with equality for a segment
(`Affine.Simplex.two_mul_inradius_eq_dist`). A height is at most the length of each edge at its
vertex (`Affine.Simplex.height_le_dist`), so every edge of a simplex is at least `2 r` long
(`Affine.Simplex.two_mul_inradius_le_dist`), and in particular the diameter of the closed simplex
is at least `2 r`
(`Affine.Simplex.two_mul_inradius_le_diam_closedInterior`).

In finite element analysis these facts say that a simplicial cell is star-shaped with respect to
its inscribed ball, and that the ratio of the diameter of a cell to the diameter of its inscribed
ball, its shape parameter, is at least one; the edge bound lets shape regularity of a cell
control the size of its faces.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Definition 11.2 and the proof of Proposition 11.6.
-/

public section

open Metric Set
open scoped Finset

namespace Affine.Simplex

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] {n : ℕ} [NeZero n] (s : Simplex ℝ P n)

/-- A point at distance less than the inradius from the incenter has positive signed distance to
the affine span of every facet. -/
theorem signedInfDist_pos_of_mem_ball {p : P} (hp : p ∈ ball s.incenter s.inradius)
    (i : Fin (n + 1)) : 0 < s.signedInfDist i p := by
  -- The signed distance changes by at most the distance moved, and
  -- `signedInfDist_incenter` gives its value at the incenter.
  have hle (v : V) (q : P) : signedDist v q s.incenter - dist s.incenter p ≤ signedDist v q p := by
    have htri := signedDist_triangle_left v q p s.incenter
    have habs := (abs_le.mp (abs_signedDist_le_dist v s.incenter p)).1
    linarith
  have hinc := s.signedInfDist_incenter i
  rw [signedInfDist, AffineSubspace.signedInfDist_def] at hinc ⊢
  refine lt_of_lt_of_le ?_ (hle _ _)
  rw [hinc, sub_pos, dist_comm]
  exact hp

/-- A point of the affine span of a simplex at distance less than the inradius from the incenter
lies in the open simplex. -/
theorem ball_incenter_inradius_inter_affineSpan_subset_interior :
    ball s.incenter s.inradius ∩ affineSpan ℝ (range s.points) ⊆ s.interior := by
  rintro p ⟨hp, hspan⟩
  obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hspan
  -- The `i`-th signed distance is `w i` times a nonnegative height, so every weight is positive.
  have hpos (i : Fin (n + 1)) : 0 < w i := by
    have h := s.signedInfDist_pos_of_mem_ball hp i
    rw [s.signedInfDist_affineCombination i hw] at h
    exact pos_of_mul_pos_left h (norm_nonneg _)
  rw [affineCombination_mem_interior_iff hw]
  refine fun i ↦ ⟨hpos i, ?_⟩
  obtain ⟨j, hj⟩ := exists_ne i
  rw [← hw]
  exact Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j) (hpos j)
    fun k _ _ ↦ (hpos k).le

/-- The open ball about the incenter with radius the inradius lies in the open simplex, for a
simplex spanning the whole space. -/
theorem ball_incenter_inradius_subset_interior (hs : affineSpan ℝ (range s.points) = ⊤) :
    ball s.incenter s.inradius ⊆ s.interior := fun p hp ↦
  s.ball_incenter_inradius_inter_affineSpan_subset_interior
    ⟨hp, hs ▸ AffineSubspace.mem_top ℝ V p⟩

/-- The inverse inradius of a simplex is the sum of the inverses of its heights. -/
theorem inv_inradius_eq_sum_inv_height : s.inradius⁻¹ = ∑ i, (s.height i)⁻¹ := by
  rw [inradius_eq_abs_inv_sum, abs_of_pos (inv_pos.2 s.sum_excenterWeightsUnnorm_empty_pos),
    inv_inv]
  simp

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

/-- The diameter `2 r` of the inscribed ball of a simplex is at most each of its heights. -/
theorem two_mul_inradius_le_height (i : Fin (n + 1)) : 2 * s.inradius ≤ s.height i := by
  -- The inverse heights of the other vertices sum to at least the inverse height of `i`: for a
  -- segment both heights are its length, and in higher dimension Mathlib's
  -- `inv_height_lt_sum_inv_height` gives a strict inequality.
  have hsum : (s.height i)⁻¹ ≤ ∑ j ∈ {k | k ≠ i}, (s.height j)⁻¹ := by
    obtain _ | _ | n := n
    · exact absurd rfl (NeZero.ne 0)
    · fin_cases i <;> simp [Finset.filter_ne']
    · exact (s.inv_height_lt_sum_inv_height i).le
  have hinv : 2 * (s.height i)⁻¹ ≤ s.inradius⁻¹ := by
    rw [inv_inradius_eq_sum_inv_height, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.filter_ne']
    linarith
  have hr := s.inradius_pos
  have hh := s.height_pos i
  field_simp at hinv
  linarith

/-- Every edge of a simplex is at least as long as the diameter `2 r` of its inscribed ball. -/
theorem two_mul_inradius_le_dist {i j : Fin (n + 1)} (hij : i ≠ j) :
    2 * s.inradius ≤ dist (s.points i) (s.points j) :=
  (s.two_mul_inradius_le_height i).trans (s.height_le_dist hij)

/-- The diameter `2 r` of the inscribed ball of a segment is its length. -/
theorem two_mul_inradius_eq_dist (s : Simplex ℝ P 1) :
    2 * s.inradius = dist (s.points 0) (s.points 1) := by
  have h := s.inv_inradius_eq_sum_inv_height
  have hr := s.inradius_pos
  have hd : 0 < dist (s.points 0) (s.points 1) := by simpa using s.height_pos 0
  rw [Fin.sum_univ_two, height_eq_dist, height_eq_dist] at h
  field_simp at h
  linarith

/-- The diameter of a closed simplex is at least the diameter `2 r` of its inscribed ball. -/
theorem two_mul_inradius_le_diam_closedInterior : 2 * s.inradius ≤ diam s.closedInterior :=
  (s.two_mul_inradius_le_dist (Fin.last_pos'.ne' : Fin.last n ≠ 0)).trans <|
    dist_le_diam_of_mem s.isCompact_closedInterior.isBounded (s.point_mem_closedInterior _)
      (s.point_mem_closedInterior _)

end Affine.Simplex
