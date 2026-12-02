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
(`TauCeti.half_norm_le_norm_of_norm_sub_le_half`) and at most `2 ‖w‖`. When `‖w‖ > 0`, the
inverse squares `‖w'‖⁻²` and `‖w‖⁻²` are therefore within the factor `4` of each other
(`TauCeti.inv_norm_sq_le_four_mul_inv_norm_sq_of_norm_sub_le_half`,
`TauCeti.inv_four_mul_inv_norm_sq_le_inv_norm_sq_of_norm_sub_le_half`). Such comparisons show,
for instance, that weights like `|w|⁻²` vary by a bounded factor on balls whose radius is a fixed
fraction of the distance to the singularity.
-/

public section

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] {w w' : E}

/-- A point within `‖w‖ / 2` of `w` has norm at least `‖w‖ / 2`. -/
theorem half_norm_le_norm_of_norm_sub_le_half (h : ‖w' - w‖ ≤ ‖w‖ / 2) : ‖w‖ / 2 ≤ ‖w'‖ := by
  have := norm_sub_norm_le w w'
  rw [norm_sub_rev] at this
  linarith

/-- If `w'` is within `‖w‖ / 2` of a point `w` of positive norm, then `‖w'‖⁻² ≤ 4 ‖w‖⁻²`. -/
theorem inv_norm_sq_le_four_mul_inv_norm_sq_of_norm_sub_le_half (hw : 0 < ‖w‖)
    (h : ‖w' - w‖ ≤ ‖w‖ / 2) : (‖w'‖ ^ 2)⁻¹ ≤ 4 * (‖w‖ ^ 2)⁻¹ :=
  calc (‖w'‖ ^ 2)⁻¹ ≤ ((‖w‖ / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) (half_norm_le_norm_of_norm_sub_le_half h) 2)
    _ = 4 * (‖w‖ ^ 2)⁻¹ := by rw [div_pow, inv_div]; ring

/-- If `w'` is within `‖w‖ / 2` of a point `w` of positive norm, then `‖w‖⁻² / 4 ≤ ‖w'‖⁻²`. -/
theorem inv_four_mul_inv_norm_sq_le_inv_norm_sq_of_norm_sub_le_half (hw : 0 < ‖w‖)
    (h : ‖w' - w‖ ≤ ‖w‖ / 2) : 4⁻¹ * (‖w‖ ^ 2)⁻¹ ≤ (‖w'‖ ^ 2)⁻¹ := by
  have hw' : 0 < ‖w'‖ := (half_pos hw).trans_le (half_norm_le_norm_of_norm_sub_le_half h)
  have h₂ : ‖w'‖ ≤ 2 * ‖w‖ := by
    have := norm_le_norm_add_norm_sub' w' w
    linarith
  calc 4⁻¹ * (‖w‖ ^ 2)⁻¹ = ((2 * ‖w‖) ^ 2)⁻¹ := by ring
    _ ≤ (‖w'‖ ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hw'.le h₂ 2)

end TauCeti
