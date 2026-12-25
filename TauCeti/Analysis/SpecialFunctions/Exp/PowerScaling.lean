/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponential bounds for powers at the scale `n ^ (1 / α)`

Since `n |u / n ^ (1 / α)| ^ α = |u| ^ α`, a bound `‖χ v‖ ≤ exp (-c |v| ^ α)` for `|v| ≤ δ` passes
to the rescaled powers: `‖χ (u / n ^ (1 / α))‖ ^ n ≤ exp (-c |u| ^ α)` on the growing window
`|u| ≤ δ n ^ (1 / α)`. For `α = 2` this is a Gaussian bound at the scale `√n`. In limit theorems `χ`
is a characteristic function, and the bound dominates those of the normalized sums.

## Main results

* `Real.norm_comp_div_rpow_inv_pow_le`: the bound for an exponent `α ≠ 0`.
* `Real.norm_comp_div_sqrt_pow_le`: the Gaussian case, at the scale `√n`.
-/

public section

namespace Real

variable {E : Type*} [SeminormedAddGroup E] {χ : ℝ → E} {α δ c u : ℝ} {n : ℕ}

/-- **Exponential bounds at the scale `n ^ (1 / α)`.** On the window `|u| ≤ δ n ^ (1 / α)`, with
`α ≠ 0`, a bound `‖χ v‖ ≤ exp (-c |v| ^ α)` for `|v| ≤ δ` gives
`‖χ (u / n ^ (1 / α))‖ ^ n ≤ exp (-c |u| ^ α)`. For `n = 0` the window is `u = 0`. -/
theorem norm_comp_div_rpow_inv_pow_le (hα : α ≠ 0)
    (hχ : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ exp (-c * |v| ^ α)) (hu : |u| ≤ δ * (n : ℝ) ^ α⁻¹) :
    ‖χ (u / (n : ℝ) ^ α⁻¹)‖ ^ n ≤ exp (-c * |u| ^ α) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain rfl : u = 0 := by simpa [zero_rpow (inv_ne_zero hα)] using hu
    simp [zero_rpow hα]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have ha : 0 < (n : ℝ) ^ α⁻¹ := rpow_pos_of_pos hn' _
  have hv : |u / (n : ℝ) ^ α⁻¹| ≤ δ := by rwa [abs_div, abs_of_pos ha, div_le_iff₀ ha]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hχ _ hv) n).trans_eq ?_
  rw [← exp_natCast_mul, mul_left_comm, mul_abs_div_rpow_inv_rpow hn' hα]

/-- **Gaussian bounds at the scale `√n`.** On the window `|u| ≤ δ √n`, a bound
`‖χ v‖ ≤ exp (-c v²)` for `|v| ≤ δ` gives `‖χ (u / √n)‖ ^ n ≤ exp (-c u²)`. -/
theorem norm_comp_div_sqrt_pow_le (hχ : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ exp (-c * v ^ 2))
    (hu : |u| ≤ δ * √n) : ‖χ (u / √n)‖ ^ n ≤ exp (-c * u ^ 2) := by
  have hs : √(n : ℝ) = (n : ℝ) ^ (2 : ℝ)⁻¹ := by rw [sqrt_eq_rpow, one_div]
  have h := norm_comp_div_rpow_inv_pow_le (χ := χ) (δ := δ) (c := c) two_ne_zero
    (by simpa using hχ) (hs ▸ hu)
  simpa [hs] using h

end Real
