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
(`Affine.Simplex.ball_incenter_inradius_subset_interior`). Consequently the diameter of the closed
simplex is at least the diameter `2 r` of its inscribed ball
(`Affine.Simplex.two_mul_inradius_le_diam_closedInterior`).

In finite element analysis these facts say that a simplicial cell is star-shaped with respect to
its inscribed ball, and that the ratio of the diameter of a cell to the diameter of its inscribed
ball, its shape parameter, is at least one.

The proof reads the barycentric coordinates of a point of the affine span off its signed
distances to the facets (`Affine.Simplex.signedInfDist_affineCombination`): a signed distance
changes by at most the distance moved, and it equals the inradius at the incenter.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Definition 11.2.
-/

public section

open Metric Set
open scoped Finset

namespace Affine.Simplex

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] {n : ℕ} [NeZero n] (s : Simplex ℝ P n)

/-- A point at distance less than the inradius from the incenter has positive signed distance to
the affine span of every facet: the signed distance equals the inradius at the incenter and
changes by at most the distance moved. -/
theorem signedInfDist_pos_of_mem_ball {p : P} (hp : p ∈ ball s.incenter s.inradius)
    (i : Fin (n + 1)) : 0 < s.signedInfDist i p := by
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

/-- The diameter of a closed simplex is at least the diameter `2 r` of its inscribed ball. -/
theorem two_mul_inradius_le_diam_closedInterior : 2 * s.inradius ≤ diam s.closedInterior := by
  -- With `v` an edge vector and `t < r`, the points `c ± (t / ‖v‖) • v` lie in the affine span
  -- at distance `t` from the incenter `c`, hence in the simplex, and they are `2 t` apart.
  set c := s.incenter
  have hne : s.points (Fin.last n) ≠ s.points 0 :=
    s.independent.injective.ne (Fin.last_pos'.ne' : Fin.last n ≠ 0)
  set v := s.points (Fin.last n) -ᵥ s.points 0
  have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hne)
  have hvdir : v ∈ (affineSpan ℝ (range s.points)).direction :=
    AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (mem_range_self _))
      (mem_affineSpan ℝ (mem_range_self _))
  have hbdd := s.isCompact_closedInterior.isBounded
  refine le_of_forall_lt fun d hd ↦ ?_
  obtain ⟨t, ht, htr⟩ : ∃ t, max (d / 2) 0 < t ∧ t < s.inradius :=
    exists_between (max_lt (by linarith) s.inradius_pos)
  have hmem (a : ℝ) (ha : |a| = t) :
      (a / ‖v‖) • v +ᵥ c ∈ s.closedInterior := by
    refine s.interior_subset_closedInterior
      (s.ball_incenter_inradius_inter_affineSpan_subset_interior ⟨?_, ?_⟩)
    · rw [mem_ball, dist_vadd_left, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ hv,
        Real.norm_eq_abs, ha]
      exact htr
    · exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ _ hvdir) s.incenter_mem_affineSpan_range
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht
  have hdist : dist ((t / ‖v‖) • v +ᵥ c) ((-t / ‖v‖) • v +ᵥ c) = 2 * t := by
    rw [dist_vadd_cancel_right, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_div,
      sub_neg_eq_add, ← two_mul, abs_div, abs_norm, div_mul_cancel₀ _ hv,
      abs_of_pos (by positivity)]
  have hle := dist_le_diam_of_mem hbdd (hmem t (abs_of_pos ht0))
    (hmem (-t) (by rw [abs_neg, abs_of_pos ht0]))
  linarith [le_max_left (d / 2) 0]

end Affine.Simplex
