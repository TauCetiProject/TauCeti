/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Geometry.Euclidean.Triangle

/-!
# The ball about the midpoint of two points

The ball whose diameter is the segment from `x` to `y` touches the sphere of radius `dist x y`
about `x` from inside at `y`. Its interior lies in the ball of radius `dist x y` about `x`, in
every seminormed real vector space (`TauCeti.ball_midpoint_subset_ball`). In a Euclidean affine
space the whole closed ball lies there, except for the point `y`
(`TauCeti.closedBall_midpoint_subset_insert_ball`): by Apollonius's theorem,
`dist z x ^ 2 + dist z y ^ 2 ≤ dist x y ^ 2` on it.

This is the interior ball used in the proof of Hopf's boundary-point lemma.
-/

public section

namespace TauCeti

open Metric

/-- The open ball of radius `dist x y / 2` about the midpoint of `x` and `y` lies in the ball of
radius `dist x y` about `x`. -/
theorem ball_midpoint_subset_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : ball (midpoint ℝ x y) (dist x y / 2) ⊆ ball x (dist x y) :=
  ball_subset_ball' (by rw [dist_midpoint_left, Real.norm_ofNat]; linarith)

/-- In a Euclidean affine space, the closed ball of radius `dist x y / 2` about the midpoint of `x`
and `y` lies in the ball of radius `dist x y` about `x`, except for the point `y`: by Apollonius's
theorem, `dist z x ^ 2 + dist z y ^ 2 ≤ dist x y ^ 2` on it. -/
theorem closedBall_midpoint_subset_insert_ball {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] (x y : P) :
    closedBall (midpoint ℝ x y) (dist x y / 2) ⊆ insert y (ball x (dist x y)) := by
  intro z hz
  rcases eq_or_ne z y with rfl | hzy
  · exact Set.mem_insert z _
  refine Set.mem_insert_of_mem _ (mem_ball.mpr ?_)
  have h := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
    z x y
  have hpos : 0 < dist z y := dist_pos.mpr hzy
  rw [mem_closedBall] at hz
  nlinarith [dist_nonneg (x := z) (y := x), dist_nonneg (x := z) (y := midpoint ℝ x y)]

end TauCeti
