/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.StrictConvexBetween

/-!
# Point reflections and the exterior sphere condition for a ball

The point reflection of `c` through `ξ` is `Equiv.pointReflection ξ c = 2 ξ - c`; in particular
the reflection of the origin through `ξ` is `2 ξ` (`Equiv.pointReflection_zero_right`).

In a metric affine space over a strictly convex real normed space (for instance a real inner
product space), a ball `ball c r` satisfies the **exterior sphere condition** at each point
`ξ ∈ sphere c r`, with the pole `2 ξ - c`: the closed ball of radius `r` about this pole meets the
closed ball `closedBall c r` only at `ξ`. Mathlib's `dist_left_pointReflection` puts `ξ` at
distance `dist ξ c` from the pole, and every other point of `closedBall c r` is strictly farther
from it.

## Main declarations

* `Equiv.pointReflection_zero_right`: the reflection of `0` through `ξ` is `2 • ξ`.
* `TauCeti.lt_dist_pointReflection`: every point `x ≠ ξ` with `dist x c ≤ dist ξ c` is farther
  than `dist ξ c` from `Equiv.pointReflection ξ c`.
* `TauCeti.dist_lt_dist_pointReflection`: for `ξ ∈ sphere c r`, every point `x ≠ ξ` of
  `closure (ball c r)` is farther from `Equiv.pointReflection ξ c` than `ξ` is.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 2.8 (the exterior sphere condition).
-/

public section

open Metric

/-- The reflection of the origin through `x` is `2 • x`. -/
theorem Equiv.pointReflection_zero_right {R G : Type*} [Semiring R] [AddCommGroup G] [Module R G]
    (x : G) : Equiv.pointReflection x (0 : G) = (2 : R) • x := by
  rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, sub_zero, two_smul]

namespace TauCeti

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [StrictConvexSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P] {c ξ x : P}

/-- **The exterior sphere condition for a ball.** Every point `x ≠ ξ` at distance at most
`dist ξ c` from `c` is farther than `dist ξ c` from the reflection `2 ξ - c` of `c` through `ξ`.
Indeed, `c` is at distance `2 dist ξ c` from the reflection, so by the triangle inequality `x`
is at distance at least `dist ξ c` from it, and equality would make `x` the midpoint `ξ` of `c`
and the reflection, by strict convexity. -/
theorem lt_dist_pointReflection (hx : dist x c ≤ dist ξ c) (hxξ : x ≠ ξ) :
    dist ξ c < dist x (Equiv.pointReflection ξ c) := by
  have hcp : dist c (Equiv.pointReflection ξ c) = 2 * dist ξ c := by
    rw [dist_right_pointReflection ℝ, Real.norm_two]
  have htri := dist_triangle c x (Equiv.pointReflection ξ c)
  rw [dist_comm c x] at htri
  by_contra! h
  refine hxξ ((eq_midpoint_of_dist_eq_half ?_ ?_).trans (midpoint_pointReflection_right ξ c))
  · rw [hcp, dist_comm]
    linarith
  · rw [hcp]
    linarith

/-- **The exterior sphere condition for a ball**, in the form taken by the exterior sphere
barriers: for `ξ` on `sphere c r`, every point `x ≠ ξ` of `closure (ball c r)` is farther from
the reflection `2 ξ - c` of `c` through `ξ` than `ξ` is. -/
theorem dist_lt_dist_pointReflection {r : ℝ} (hξ : ξ ∈ sphere c r) :
    ∀ x ∈ closure (ball c r), x ≠ ξ →
      dist ξ (Equiv.pointReflection ξ c) < dist x (Equiv.pointReflection ξ c) := by
  intro x hx hxξ
  rw [mem_sphere] at hξ
  rw [dist_left_pointReflection]
  refine lt_dist_pointReflection ?_ hxξ
  rw [hξ]
  exact closure_ball_subset_closedBall hx

end TauCeti
