/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Stirling
import TauCeti.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Wallis-type upper bounds for central binomial coefficients

The partial Wallis products are `W n = ((2n + 1) (C(2n, n) / 4 ^ n)²)⁻¹`
(`Real.Wallis.W_eq_inv_mul_centralBinom_div_four_pow_sq`). With this, the lower bound
`((2k + 1)/(2k + 2)) (π/2) ≤ W k` (`Real.Wallis.le_W`) gives the classical upper bound
`C(2n, n) ≤ 4 ^ n / √(π n)` for the central binomial coefficient when `n ≠ 0`
(`Nat.centralBinom_mul_sqrt_pi_mul_le_four_pow`), sharp as `n → ∞`. For every row `n ≠ 0` it
gives the bound `C(n, ⌊n/2⌋) ≤ 2 ^ n √(2 / (π n))` for the largest binomial coefficient
(`Nat.choose_middle_mul_sqrt_pi_mul_div_two_le_two_pow`), which is the constant in Reusken's
smoothing estimate. Both are stated without division, and then hold for every `n`. The convergence
`W n → π / 2` gives the asymptotics `C(2n, n) ∼ 4 ^ n / √(π n)`.

They sharpen the elementary bounds `Nat.centralBinom_mul_sqrt_le_four_pow` (for `n ≥ 1`) and
`Nat.choose_middle_mul_sqrt_le_two_pow` (for `n ≥ 2`), which have `√(2n + 1)` and `√(n + 1)` in
place of `√(π n)` and `√(π n / 2)`.

## Main results

* `Real.Wallis.W_eq_inv_mul_centralBinom_div_four_pow_sq`: `W n = ((2n + 1) (C(2n, n) / 4 ^ n)²)⁻¹`.
* `Nat.centralBinom_mul_sqrt_pi_mul_le_four_pow`: `C(2n, n) √(π n) ≤ 4 ^ n`.
* `Nat.tendsto_centralBinom_mul_sqrt_pi_mul_div_four_pow`: `C(2n, n) √(π n) / 4 ^ n → 1`.
* `Nat.choose_middle_mul_sqrt_pi_mul_div_two_le_two_pow`: `C(n, n / 2) √(π n / 2) ≤ 2 ^ n`.

## References

* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed., Springer,
  2016, proof of Theorem 11.30, where the middle binomial bound enters Reusken's estimate.
-/

public section

open Filter Real
open scoped Topology

namespace Real.Wallis

/-- The partial Wallis product in terms of the central binomial coefficient:
`W n = ((2n + 1) (C(2n, n) / 4 ^ n)²)⁻¹`. -/
theorem W_eq_inv_mul_centralBinom_div_four_pow_sq (n : ℕ) :
    W n = ((2 * n + 1) * ((n.centralBinom : ℝ) / 4 ^ n) ^ 2)⁻¹ := by
  have hfac : (n.centralBinom : ℝ) * n.factorial * n.factorial = (2 * n).factorial :=
    mod_cast Nat.centralBinom_mul_factorial_mul_factorial n
  have h16 : (2 : ℝ) ^ (4 * n) = (4 ^ n) ^ 2 := by
    rw [pow_mul, ← pow_mul (4 : ℝ), mul_comm n 2, pow_mul]
    norm_num
  rw [W_eq_factorial_ratio, ← hfac, h16]
  field_simp

end Real.Wallis

namespace Nat

/-- The partial Wallis products bound the squared central binomial coefficient:
`C(2n, n)² (2n + 1)² π ≤ 4 (n + 1) 16 ^ n`. -/
theorem centralBinom_sq_mul_sq_mul_pi_le (n : ℕ) :
    (n.centralBinom : ℝ) ^ 2 * (2 * n + 1) ^ 2 * π ≤ 4 * (n + 1) * 16 ^ n := by
  have hW := Wallis.le_W n
  have hc : (0 : ℝ) < n.centralBinom := mod_cast n.centralBinom_pos
  have h16 : (16 : ℝ) ^ n = (4 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [Wallis.W_eq_inv_mul_centralBinom_div_four_pow_sq, div_pow, ← h16] at hW
  field_simp at hW
  linarith

/-- **The Wallis bound on the central binomial coefficient**: `C(2n, n) √(π n) ≤ 4 ^ n`, that is,
`C(2n, n) ≤ 4 ^ n / √(π n)` for `n ≠ 0`. -/
theorem centralBinom_mul_sqrt_pi_mul_le_four_pow (n : ℕ) :
    (n.centralBinom : ℝ) * √(π * n) ≤ 4 ^ n := by
  have h := centralBinom_sq_mul_sq_mul_pi_le n
  have h4 : (4 : ℝ) * n * (n + 1) ≤ (2 * n + 1) ^ 2 := by nlinarith
  have h16 : (16 : ℝ) ^ n = (4 ^ n) ^ 2 := by rw [pow_right_comm]; norm_num
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, sq_sqrt (by positivity), ← h16]
  nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ n.centralBinom ^ 2 * π)]

/-- **Asymptotics of the central binomial coefficient**: `C(2n, n) √(π n) / 4 ^ n → 1`, that is,
`C(2n, n) ∼ 4 ^ n / √(π n)`. -/
theorem tendsto_centralBinom_mul_sqrt_pi_mul_div_four_pow :
    Tendsto (fun n : ℕ ↦ (n.centralBinom : ℝ) * √(π * n) / 4 ^ n) atTop (𝓝 1) := by
  -- The square is `(n / (2n + 1)) π / W n`.
  have hsq (n : ℕ) : (n.centralBinom : ℝ) * √(π * n) / 4 ^ n =
      √((n : ℝ) / (2 * n + 1) * π / Wallis.W n) := by
    have hc : (0 : ℝ) < n.centralBinom := mod_cast n.centralBinom_pos
    rw [Wallis.W_eq_inv_mul_centralBinom_div_four_pow_sq]
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    rw [div_pow, div_pow, mul_pow, sq_sqrt (by positivity)]
    field_simp
  have hlim := (((Stirling.tendsto_self_div_two_mul_self_add_one.mul_const π).div
    Wallis.tendsto_W_nhds_pi_div_two (by positivity)).sqrt)
  simp only [hsq]
  convert hlim using 2
  rw [one_div, inv_mul_eq_div, div_self (by positivity), Real.sqrt_one]

/-- **The largest binomial coefficient** of the row `n` satisfies `C(n, n / 2) √(π n / 2) ≤ 2 ^ n`,
that is, `C(n, n / 2) ≤ 2 ^ n √(2 / (π n))` for `n ≠ 0`. -/
theorem choose_middle_mul_sqrt_pi_mul_div_two_le_two_pow (n : ℕ) :
    (n.choose (n / 2) : ℝ) * √(π * n / 2) ≤ 2 ^ n := by
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · have h := centralBinom_mul_sqrt_pi_mul_le_four_pow m
    rw [centralBinom_eq_two_mul_choose] at h
    rwa [show 2 * m / 2 = m by omega, show π * ((2 * m : ℕ) : ℝ) / 2 = π * m by push_cast; ring,
      pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  · have h := centralBinom_mul_sqrt_pi_mul_le_four_pow (m + 1)
    rw [show (2 * m + 1) / 2 = m by omega]
    have hs : √(π * ↑(2 * m + 1) / 2) ≤ √(π * ↑(m + 1)) := by
      gcongr
      push_cast
      linarith [pi_pos]
    calc ((2 * m + 1).choose m : ℝ) * √(π * ↑(2 * m + 1) / 2)
        ≤ ((2 * m + 1).choose m : ℝ) * √(π * ↑(m + 1)) := by gcongr
      _ ≤ 2 ^ (2 * m + 1) := by
        have h4 : (4 : ℝ) ^ (m + 1) = 2 * 2 ^ (2 * m + 1) := by
          rw [pow_succ, pow_succ, pow_mul]
          ring
        rw [centralBinom_succ_eq_two_mul_choose, cast_mul, cast_two, h4] at h
        linarith

end Nat
