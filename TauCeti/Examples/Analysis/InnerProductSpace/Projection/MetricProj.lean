/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.InnerProductSpace.Projection.Box

/-!
# Examples of metric projections onto closed convex sets

The metric projection onto the closed unit ball divides by `max 1 ‖x‖`, the projection onto the
nonnegative orthant of `EuclideanSpace ℝ ι` takes the positive part of every coordinate, and the
projection of `ℝ` onto `[-1, 1]` is `max (-1) (min 1 x)`. On the empty set the metric projection
takes its junk value `0`.
-/

open Set TauCeti Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The metric projection onto the closed unit ball is `x / max 1 ‖x‖`. -/
example (x : E) : metricProj (closedBall (0 : E) 1) x = (max 1 ‖x‖)⁻¹ • x := by
  rw [metricProj_closedBall 0 zero_le_one, centeredRadialRetraction_zero, radialRetraction_def]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  rcases le_total ‖x‖ 1 with h | h
  · rw [max_eq_left h, inv_one, min_eq_left (one_le_one_div hx' h)]
  · rw [max_eq_right h, min_eq_right ((div_le_one hx').2 h), one_div]

/-- The metric projection onto the nonnegative orthant of `EuclideanSpace ℝ ι` is the
coordinatewise positive part `max (x i) 0`. -/
example {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    metricProj (WithLp.ofLp ⁻¹' Ici 0) x = WithLp.toLp 2 fun i ↦ max (x i) 0 := by
  simp only [metricProj_preimage_ofLp_Ici, Pi.zero_apply, max_comm (0 : ℝ)]

/-- The metric projection of `ℝ` onto `[-1, 1]` is `max (-1) (min 1 x)`. -/
example (x : ℝ) : metricProj (Icc (-1) 1) x = max (-1) (min 1 x) := by
  rw [metricProj_Icc (by norm_num), max_min_distrib_left, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]

/-- A point to the right of `[-1, 1]` projects to `1`, one to the left to `-1`, and a point
inside is fixed. -/
example : metricProj (Icc (-1 : ℝ) 1) 3 = 1 ∧ metricProj (Icc (-1 : ℝ) 1) (-3) = -1 ∧
    metricProj (Icc (-1 : ℝ) 1) (1 / 2) = 1 / 2 := by
  norm_num [metricProj_Icc]

/-- On the empty set no nearest point exists and the metric projection is `0`. -/
example (x : E) : metricProj (∅ : Set E) x = 0 :=
  metricProj_empty x
