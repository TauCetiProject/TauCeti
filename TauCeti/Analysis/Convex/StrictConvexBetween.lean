/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Convex.StrictConvexBetween

/-!
# The ball about the midpoint of two points in a strictly convex space

The ball whose diameter is the segment from `x` to `y` touches the sphere of radius `dist x y`
about `x` from inside at `y`. Its interior lies in the ball of radius `dist x y` about `x`, in
every seminormed real affine space (`TauCeti.ball_midpoint_subset_ball`, in
`TauCeti.Analysis.Normed.Module.Ball`). In an affine space over a strictly convex real normed
space the whole closed ball lies there, except for the point `y`
(`TauCeti.closedBall_midpoint_subset_insert_ball`): a point `z` of the closed ball with
`dist x z = dist x y` makes the triangle inequality through the midpoint an equality, which in a
strictly convex space forces the midpoint to be the midpoint of `x` and `z`, and so `z = y`.

This is the interior ball used in the proof of Hopf's boundary-point lemma.
-/

public section

namespace TauCeti

open Metric

/-- In an affine space over a strictly convex real normed space, the closed ball of radius
`dist x y / 2` about the midpoint of `x` and `y` lies in the ball of radius `dist x y` about `x`,
except for the point `y`. -/
theorem closedBall_midpoint_subset_insert_ball {V P : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [StrictConvexSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] (x y : P) :
    closedBall (midpoint ℝ x y) (dist x y / 2) ⊆ insert y (ball x (dist x y)) := by
  intro z hz
  rw [mem_closedBall, dist_comm] at hz
  rw [Set.mem_insert_iff, mem_ball, dist_comm]
  by_contra! h
  have hxm : dist x (midpoint ℝ x y) = dist x y / 2 := by
    rw [dist_left_midpoint, Real.norm_two]
    ring
  -- The triangle inequality through the midpoint is an equality.
  have htri := dist_triangle x (midpoint ℝ x y) z
  have hxz : dist x z = dist x y := le_antisymm (by linarith) h.2
  have hmid : midpoint ℝ x y = midpoint ℝ x z :=
    eq_midpoint_of_dist_eq_half (by rw [hxz, hxm]) (le_antisymm (hxz ▸ hz) (by linarith))
  -- Both `y` and `z` are the reflection of `x` in this midpoint.
  exact h.1 ((midpoint_eq_iff.mp hmid.symm).symm.trans (midpoint_eq_iff.mp rfl))

end TauCeti
