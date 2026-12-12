/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Norms of nearby points

In a seminormed additive group, a point `w'` within `‖w‖ / 2` of `w` has norm at least `‖w‖ / 2`
(`TauCeti.half_norm_le_norm_of_norm_sub_le_half`) and at most `2 ‖w‖`
(`TauCeti.norm_le_two_mul_norm_of_norm_sub_le_half`). The inverse squares `‖w'‖⁻²` and `‖w‖⁻²`
are therefore within the factor `4` of each other, with the convention `0⁻¹ = 0` when `‖w‖ = 0`
(`TauCeti.inv_norm_sq_le_four_mul_inv_norm_sq_of_norm_sub_le_half`,
`TauCeti.inv_four_mul_inv_norm_sq_le_inv_norm_sq_of_norm_sub_le_half`). Such comparisons show,
for instance, that weights like `|w|⁻²` vary by a bounded factor on balls whose radius is a fixed
fraction of the distance to the singularity.

* `TauCeti.norm_sub_mem_Icc_of_mem_closedBall`: on the closed disc of radius `c ‖a - z‖` about
  `z`, `c ≤ 1 / 2`, the distance to `a` is between `‖a - z‖ / 2` and `2 ‖a - z‖`.
-/

public section

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] {w w' : E}

/-- A point within `‖w‖ / 2` of `w` has norm at least `‖w‖ / 2`. -/
theorem half_norm_le_norm_of_norm_sub_le_half (h : ‖w' - w‖ ≤ ‖w‖ / 2) : ‖w‖ / 2 ≤ ‖w'‖ := by
  have := norm_sub_norm_le w w'
  rw [norm_sub_rev] at this
  linarith

/-- A point within `‖w‖ / 2` of `w` has norm at most `2 ‖w‖`. -/
theorem norm_le_two_mul_norm_of_norm_sub_le_half (h : ‖w' - w‖ ≤ ‖w‖ / 2) : ‖w'‖ ≤ 2 * ‖w‖ := by
  linarith [norm_le_norm_add_norm_sub' w' w, norm_nonneg w]

/-- On the closed disc of radius `c ‖a - z‖` about `z`, with `c ≤ 1 / 2`, the distance to `a` lies
between `‖a - z‖ / 2` and `2 ‖a - z‖`. -/
theorem norm_sub_mem_Icc_of_mem_closedBall {E : Type*} [SeminormedAddCommGroup E] {a z w : E}
    {c : ℝ} (hc : c ≤ 1 / 2) (hw : w ∈ Metric.closedBall z (c * ‖a - z‖)) :
    ‖a - w‖ ∈ Set.Icc (‖a - z‖ / 2) (2 * ‖a - z‖) := by
  have hw' : ‖w - z‖ ≤ ‖a - z‖ / 2 := by
    have := (Metric.mem_closedBall.1 hw).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg (a - z)))
    simpa only [dist_eq_norm, one_div_mul_eq_div] using this
  have h : ‖(a - w) - (a - z)‖ ≤ ‖a - z‖ / 2 := by
    simpa only [sub_sub_sub_cancel_left, norm_sub_rev] using hw'
  exact ⟨half_norm_le_norm_of_norm_sub_le_half h, norm_le_two_mul_norm_of_norm_sub_le_half h⟩

/-- If `w'` is within `‖w‖ / 2` of `w`, then `‖w'‖⁻² ≤ 4 ‖w‖⁻²`. -/
theorem inv_norm_sq_le_four_mul_inv_norm_sq_of_norm_sub_le_half (h : ‖w' - w‖ ≤ ‖w‖ / 2) :
    (‖w'‖ ^ 2)⁻¹ ≤ 4 * (‖w‖ ^ 2)⁻¹ := by
  rcases (norm_nonneg w).eq_or_lt with hw | hw
  · -- If `‖w‖ = 0` then also `‖w'‖ = 0`, and both sides vanish.
    have := norm_le_two_mul_norm_of_norm_sub_le_half h
    rw [← hw, mul_zero] at this
    simp [← hw, le_antisymm this (norm_nonneg w')]
  calc (‖w'‖ ^ 2)⁻¹ ≤ ((‖w‖ / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) (half_norm_le_norm_of_norm_sub_le_half h) 2)
    _ = 4 * (‖w‖ ^ 2)⁻¹ := by rw [div_pow, inv_div]; ring

/-- If `w'` is within `‖w‖ / 2` of `w`, then `‖w‖⁻² / 4 ≤ ‖w'‖⁻²`. -/
theorem inv_four_mul_inv_norm_sq_le_inv_norm_sq_of_norm_sub_le_half (h : ‖w' - w‖ ≤ ‖w‖ / 2) :
    4⁻¹ * (‖w‖ ^ 2)⁻¹ ≤ (‖w'‖ ^ 2)⁻¹ := by
  rcases (norm_nonneg w).eq_or_lt with hw | hw
  · -- If `‖w‖ = 0` the left side vanishes.
    rw [← hw, zero_pow two_ne_zero, inv_zero, mul_zero]
    positivity
  have hw' : 0 < ‖w'‖ := (half_pos hw).trans_le (half_norm_le_norm_of_norm_sub_le_half h)
  calc 4⁻¹ * (‖w‖ ^ 2)⁻¹ = ((2 * ‖w‖) ^ 2)⁻¹ := by ring
    _ ≤ (‖w'‖ ^ 2)⁻¹ := inv_anti₀ (by positivity)
        (pow_le_pow_left₀ hw'.le (norm_le_two_mul_norm_of_norm_sub_le_half h) 2)

end TauCeti
