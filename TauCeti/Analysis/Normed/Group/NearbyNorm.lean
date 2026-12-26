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

Moving `w` by at most `(1 + ‖w‖) / 2` changes the weights `max(‖w‖², 1/4)⁻¹` and `(1 + ‖w‖²)⁻¹`,
which stay bounded at the origin, by at most the factors `16` and `8`
(`TauCeti.inv_max_norm_sq_le_sixteen_mul_inv_max_norm_sq_of_norm_sub_le`,
`TauCeti.inv_sixteen_mul_inv_max_norm_sq_le_inv_max_norm_sq_of_norm_sub_le`,
`TauCeti.inv_one_add_norm_sq_le_eight_mul_inv_one_add_norm_sq_of_norm_sub_le`,
`TauCeti.inv_eight_mul_inv_one_add_norm_sq_le_inv_one_add_norm_sq_of_norm_sub_le`).

Outside the ball of radius `R > 0`, `‖w'‖ ≤ (R + ‖w' - w‖) / R * ‖w‖`
(`TauCeti.norm_le_add_norm_sub_div_mul_norm`), so a fixed translation changes norms far out by at
most a bounded factor.

A bound `r ≤ K ‖w‖` on a number `r ≥ 0` passes to every point `w'` with `‖w' - w‖ ≤ ε r` and
`K ε < 1`, with the constant `K (1 - K ε)⁻¹` (`TauCeti.le_mul_inv_mul_norm_of_norm_sub_le`).

* `TauCeti.norm_sub_mem_Icc_of_mem_closedBall`: on the closed disc of radius `c ‖a - z‖` about
  `z`, `c ≤ 1 / 2`, the distance to `a` is between `‖a - z‖ / 2` and `2 ‖a - z‖`.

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

/-- Outside the ball of radius `R > 0`, moving a point changes its norm by at most a bounded
factor: if `R ≤ ‖w‖`, then `‖w'‖ ≤ (R + ‖w' - w‖) / R * ‖w‖`. -/
theorem norm_le_add_norm_sub_div_mul_norm {R : ℝ} (hR : 0 < R) (hw : R ≤ ‖w‖) :
    ‖w'‖ ≤ (R + ‖w' - w‖) / R * ‖w‖ := by
  have h : ‖w' - w‖ * R ≤ ‖w' - w‖ * ‖w‖ := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hR]
  nlinarith [norm_le_norm_add_norm_sub' w' w]

/-- If a number `r ≥ 0` satisfies `r ≤ K ‖w‖` and `w'` is within `ε r` of `w`, where `K ε < 1`,
then `r ≤ K (1 - K ε)⁻¹ ‖w'‖`. The signs of `K` and `ε` are arbitrary. -/
theorem le_mul_inv_mul_norm_of_norm_sub_le {E : Type*} [SeminormedAddGroup E] {w w' : E}
    {r K ε : ℝ} (hr : 0 ≤ r) (hw : r ≤ K * ‖w‖) (hε : ‖w' - w‖ ≤ ε * r) (hKε : K * ε < 1) :
    r ≤ K * (1 - K * ε)⁻¹ * ‖w'‖ := by
  have h₁ := norm_le_norm_add_norm_sub w' w
  have h₂ := norm_le_norm_add_norm_sub' w' w
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (sub_pos.2 hKε)]
  rcases le_or_gt 0 K with hK | hK
  · nlinarith [mul_le_mul_of_nonneg_left h₁ hK, mul_le_mul_of_nonneg_left hε hK]
  · -- For `K < 0` the bounds force `r = 0` and `‖w‖ = 0`, hence `‖w'‖ = 0`.
    obtain rfl : r = 0 := le_antisymm (by nlinarith [norm_nonneg w]) hr
    have hw₀ : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
    have hw' : ‖w'‖ = 0 := by linarith [norm_nonneg w']
    simp [hw']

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

/-! ### Weights bounded at the origin -/

/-- If `w'` is within `(1 + ‖w‖) / 2` of `w`, then `max(‖w'‖², 1/4)⁻¹ ≤ 16 max(‖w‖², 1/4)⁻¹`. -/
theorem inv_max_norm_sq_le_sixteen_mul_inv_max_norm_sq_of_norm_sub_le
    (h : ‖w' - w‖ ≤ (1 + ‖w‖) / 2) :
    (max (‖w'‖ ^ 2) (1 / 4))⁻¹ ≤ 16 * (max (‖w‖ ^ 2) (1 / 4))⁻¹ := by
  obtain ⟨hab, -⟩ := abs_le.1 ((abs_norm_sub_norm_le w' w).trans h)
  have ha := norm_nonneg w
  have hm : ‖w‖ ^ 2 ≤ 16 * max (‖w'‖ ^ 2) (1 / 4) := by
    nlinarith [le_max_left (‖w'‖ ^ 2) (1 / 4), le_max_right (‖w'‖ ^ 2) (1 / 4),
      sq_nonneg (2 * ‖w'‖ - 1)]
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact max_le hm (by linarith [le_max_right (‖w'‖ ^ 2) (1 / 4)])

/-- If `w'` is within `(1 + ‖w‖) / 2` of `w`, then `max(‖w‖², 1/4)⁻¹ / 16 ≤ max(‖w'‖², 1/4)⁻¹`. -/
theorem inv_sixteen_mul_inv_max_norm_sq_le_inv_max_norm_sq_of_norm_sub_le
    (h : ‖w' - w‖ ≤ (1 + ‖w‖) / 2) :
    16⁻¹ * (max (‖w‖ ^ 2) (1 / 4))⁻¹ ≤ (max (‖w'‖ ^ 2) (1 / 4))⁻¹ := by
  obtain ⟨hab, hba⟩ := abs_le.1 ((abs_norm_sub_norm_le w' w).trans h)
  have ha := norm_nonneg w
  have hb := norm_nonneg w'
  have hm : ‖w'‖ ^ 2 ≤ 16 * max (‖w‖ ^ 2) (1 / 4) := by
    nlinarith [le_max_left (‖w‖ ^ 2) (1 / 4), le_max_right (‖w‖ ^ 2) (1 / 4),
      sq_nonneg (‖w‖ - 1)]
  rw [← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
  exact max_le hm (by linarith [le_max_right (‖w‖ ^ 2) (1 / 4)])

/-- If `w'` is within `(1 + ‖w‖) / 2` of `w`, then `(1 + ‖w'‖²)⁻¹ ≤ 8 (1 + ‖w‖²)⁻¹`. -/
theorem inv_one_add_norm_sq_le_eight_mul_inv_one_add_norm_sq_of_norm_sub_le
    (h : ‖w' - w‖ ≤ (1 + ‖w‖) / 2) :
    (1 + ‖w'‖ ^ 2)⁻¹ ≤ 8 * (1 + ‖w‖ ^ 2)⁻¹ := by
  obtain ⟨hab, -⟩ := abs_le.1 ((abs_norm_sub_norm_le w' w).trans h)
  have ha := norm_nonneg w
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (2 * ‖w'‖ - 1)]

/-- If `w'` is within `(1 + ‖w‖) / 2` of `w`, then `(1 + ‖w‖²)⁻¹ / 8 ≤ (1 + ‖w'‖²)⁻¹`. -/
theorem inv_eight_mul_inv_one_add_norm_sq_le_inv_one_add_norm_sq_of_norm_sub_le
    (h : ‖w' - w‖ ≤ (1 + ‖w‖) / 2) :
    8⁻¹ * (1 + ‖w‖ ^ 2)⁻¹ ≤ (1 + ‖w'‖ ^ 2)⁻¹ := by
  obtain ⟨hab, hba⟩ := abs_le.1 ((abs_norm_sub_norm_le w' w).trans h)
  rw [← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (‖w‖ - 1)]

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
