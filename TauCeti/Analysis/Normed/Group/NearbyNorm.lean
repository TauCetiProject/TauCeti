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

A norm bound that survives perturbation also passes from a dense range to the whole group
(`DenseRange.norm_le_of_bound`). Let `B x c` be a bound condition on `x` that tolerates moving `x`
by a vector of norm `δ` at the cost of replacing `c` by `c + δ`, such as `‖φ i x‖ ≤ c` for every map
`φ i` in a family of contractive additive maps. If `B (g f) c` forces `‖g f‖ ≤ c` on the range of a
map `g` with dense range, then `B x c` forces `‖x‖ ≤ c` for every `x`. This is how the norm of a
completion in a universal seminorm is characterised by the representations defining it.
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

/-- **A perturbation-stable norm bound passes from a dense range to the whole group.** Let
`B x c` be a bound condition such that `B x c` implies `B y (c + ‖y - x‖)`. If `B (g f) c` implies
`‖g f‖ ≤ c` on the dense range of `g`, then `B x c` implies `‖x‖ ≤ c` for every `x`. -/
theorem DenseRange.norm_le_of_bound {E F : Type*} [SeminormedAddCommGroup E] {g : F → E}
    (hg : DenseRange g) {B : E → ℝ → Prop} (hB : ∀ x y c, B x c → B y (c + ‖y - x‖))
    (hBg : ∀ f c, B (g f) c → ‖g f‖ ≤ c) {x : E} {c : ℝ} (hx : B x c) : ‖x‖ ≤ c := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨f, hf⟩ := hg.exists_dist_lt x (half_pos hε)
  rw [dist_eq_norm] at hf
  have hfc := hBg f _ (hB x (g f) c hx)
  rw [norm_sub_rev] at hfc
  linarith [norm_le_insert' x (g f)]
