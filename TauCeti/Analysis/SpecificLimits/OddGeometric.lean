/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Capped odd geometric series

Splitting each odd reciprocal power into a positive part and a minimum expresses a capped
prime-power sum as an uncut geometric contribution minus the total removed by the caps.
For this identity in the local gain argument for theta lifts, see Levent Alpöge's
`Formalism.MainNotions.AuxBlock8.Pf.tsum_pos_add_min`.

Over a normed division ring, the odd powers of `q` with `‖q‖ < 1` sum to `q / (1 - q²)`
(`TauCeti.hasSum_pow_two_mul_add_one`).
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
    Summable (fun j : ℕ ↦ min (a / p ^ (2 * j + 1)) (c j)) :=
  (hasSum_div_pow_two_mul_add_one a hp).summable.min_of_eventually_nonneg
    (Nat.cofinite_eq_atTop ▸ hc)

/-- An odd reciprocal geometric sum capped by subtracting `c j` and taking the positive part
is its uncut sum minus the series of minima, provided the caps are eventually nonnegative. -/
theorem tsum_max_div_pow_two_mul_add_one_sub_zero (a : ℝ) {p : ℝ} (hp : 1 < p)
    (c : ℕ → ℝ) (hc : ∀ᶠ j in atTop, 0 ≤ c j) :
    (∑' j : ℕ, max (a / p ^ (2 * j + 1) - c j) 0) =
      a * p / (p ^ 2 - 1) - ∑' j : ℕ, min (a / p ^ (2 * j + 1)) (c j) := by
  have h := hasSum_div_pow_two_mul_add_one a hp
  rw [← h.tsum_eq]
  exact h.summable.tsum_max_sub_zero_eq (Nat.cofinite_eq_atTop ▸ hc)

/-- Over a normed division ring, `∑_{k ≥ 0} q^{2k+1} = q / (1 - q²)` for `‖q‖ < 1`. -/
theorem hasSum_pow_two_mul_add_one {K : Type*} [NormedDivisionRing K] {q : K} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ q ^ (2 * k + 1)) (q / (1 - q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  rw [div_eq_mul_inv]
  exact ((hasSum_geometric_of_norm_lt_one hq2).mul_left q).congr_fun fun k ↦ by
    rw [pow_succ', pow_mul]

end TauCeti
