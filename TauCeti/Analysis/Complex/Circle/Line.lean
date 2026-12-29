/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle

/-!
# Lines in the plane at unit speed

A direction in the plane `ℂ` is a unit complex number `v : Circle`, and `t ↦ x + t v` is the motion
from `x` in the direction `v` at unit speed.

* `Circle.dist_add_ofReal_mul_self`: in the time `t` the point moves the distance `|t|`.
* `Circle.add_ofReal_mul_mem_ball`: so in a time less than `δ` it leaves a disc by less than `δ`.
* `Circle.ofReal_neg_mul_coe_neg`: reversing the time and the direction gives the same motion.
-/

public section

open Metric

namespace Circle

/-- In the time `t` a point moving at unit speed moves the distance `|t|`. -/
theorem dist_add_ofReal_mul_self (x : ℂ) (t : ℝ) (v : Circle) :
    dist (x + t * (v : ℂ)) x = |t| := by
  simp

/-- In the time `t` a point moving at unit speed leaves a disc by less than `δ`, if `|t| < δ`. -/
theorem add_ofReal_mul_mem_ball {a x : ℂ} {r t δ : ℝ} (hx : x ∈ ball a r) (ht : |t| < δ)
    (v : Circle) : x + t * (v : ℂ) ∈ ball a (r + δ) := by
  rw [mem_ball] at hx ⊢
  linarith [dist_triangle (x + t * (v : ℂ)) x a, dist_add_ofReal_mul_self x t v]

/-- Moving for the time `-t` in the direction `-v` is moving for the time `t` in the direction
`v`. -/
theorem ofReal_neg_mul_coe_neg (t : ℝ) (v : Circle) :
    ((-t : ℝ) : ℂ) * ((-v : Circle) : ℂ) = t * (v : ℂ) := by
  simp

end Circle
