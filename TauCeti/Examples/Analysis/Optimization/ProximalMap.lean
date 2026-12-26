/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Optimization.ProximalMap.SoftThreshold

/-!
# Examples of proximal maps

The proximal map of the absolute value with unit step moves points toward zero by one and sends
`[-1, 1]` to zero. The constant function `⊤` is not closed proper convex, and its proximal map is
the identity only because the penalized function has no unique minimizer.
-/

open TauCeti

/-- The absolute value with step one moves `3` to `2`. -/
example : prox (fun u : ℝ ↦ ((1 * |u| : ℝ) : EReal)) 1 3 = 2 := by
  rw [prox_mul_abs zero_le_one one_pos, softThreshold_of_le] <;> norm_num

/-- The absolute value with step one sends `1 / 2` to `0`. -/
example : prox (fun u : ℝ ↦ ((1 * |u| : ℝ) : EReal)) 1 (1 / 2) = 0 := by
  rw [prox_mul_abs zero_le_one one_pos, softThreshold_of_abs_le]
  norm_num [abs_of_pos]

/-- The absolute value with step one moves `-3` to `-2`. -/
example : prox (fun u : ℝ ↦ ((1 * |u| : ℝ) : EReal)) 1 (-3) = -2 := by
  rw [prox_mul_abs zero_le_one one_pos, softThreshold_of_le_neg] <;> norm_num

/-- The constant `⊤` is excluded by the finiteness condition. -/
example : ¬ClosedProperConvex (⊤ : ℝ → EReal) := fun h ↦
  h.exists_ne_top.elim fun _ hx ↦ hx rfl

/-- With the constant `⊤` every point minimizes the penalized function, so the proximal map
returns its argument. -/
example (x : ℝ) : prox (⊤ : ℝ → EReal) 1 x = x :=
  prox_eq_self_of_not_existsUnique fun h ↦
    zero_ne_one (α := ℝ) (h.unique (by simp) (by simp))
