/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Capped odd geometric series

Splitting each odd reciprocal power into a positive part and a minimum expresses a capped
prime-power sum as an uncut geometric contribution minus the total removed by the caps.
For this identity in the local gain argument for theta lifts, see Levent Alpöge's
`Formalism.MainNotions.AuxBlock8.Pf.tsum_pos_add_min`.
-/

public section

namespace TauCeti

open Filter

/-- The odd reciprocal powers of `p > 1`, scaled by `a`, have sum `a * p / (p² - 1)`. -/
theorem hasSum_div_pow_two_mul_add_one (a : ℝ) {p : ℝ} (hp : 1 < p) :
    HasSum (fun j : ℕ ↦ a / p ^ (2 * j + 1)) (a * p / (p ^ 2 - 1)) := by
  have hp₂ : 1 < p ^ 2 := one_lt_pow₀ hp (by decide)
  have h := (hasSum_geometric_of_lt_one (r := (p ^ 2)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ hp₂)).mul_left (a / p)
  convert h using 1
  · ext j
    rw [pow_succ, pow_mul, inv_pow]
    field_simp
  · field_simp

/-- The series of minima of odd reciprocal powers and eventually nonnegative caps converges. -/
theorem summable_min_div_pow_two_mul_add_one (a : ℝ) {p : ℝ} (hp : 1 < p)
    (c : ℕ → ℝ) (hc : ∀ᶠ j in atTop, 0 ≤ c j) :
    Summable (fun j : ℕ ↦ min (a / p ^ (2 * j + 1)) (c j)) := by
  refine (hasSum_div_pow_two_mul_add_one |a| hp).summable.of_norm_bounded_eventually_nat ?_
  filter_upwards [hc] with j hj
  let u := a / p ^ (2 * j + 1)
  calc
    ‖min u (c j)‖ ≤ |u| := by
      rw [Real.norm_eq_abs]
      rcases le_total u (c j) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, abs_of_nonneg hj]
        exact h.trans (le_abs_self _)
    _ = |a| / p ^ (2 * j + 1) := by
      dsimp only [u]
      rw [abs_div, abs_of_nonneg (pow_nonneg (zero_le_one.trans hp.le) _)]

/-- An odd reciprocal geometric sum capped by subtracting `c j` and taking the positive part
is its uncut sum minus the series of minima, provided the caps are eventually nonnegative. -/
theorem tsum_max_div_pow_two_mul_add_one_sub_zero (a : ℝ) {p : ℝ} (hp : 1 < p)
    (c : ℕ → ℝ) (hc : ∀ᶠ j in atTop, 0 ≤ c j) :
    (∑' j : ℕ, max (a / p ^ (2 * j + 1) - c j) 0) =
      a * p / (p ^ 2 - 1) - ∑' j : ℕ, min (a / p ^ (2 * j + 1)) (c j) := by
  have h := hasSum_div_pow_two_mul_add_one a hp
  rw [← h.tsum_eq, ← h.summable.tsum_sub (summable_min_div_pow_two_mul_add_one a hp c hc)]
  congr 1 with j
  rcases le_total (a / p ^ (2 * j + 1)) (c j) with hj | hj
  · rw [max_eq_right (sub_nonpos.mpr hj), min_eq_left hj, sub_self]
  · rw [max_eq_left (sub_nonneg.mpr hj), min_eq_right hj]

end TauCeti
