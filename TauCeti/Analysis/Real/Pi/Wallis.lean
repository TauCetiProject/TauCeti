/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Data.Nat.Choose.Central
import TauCeti.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Wallis-type upper bounds for central binomial coefficients

The lower bound `((2k + 1)/(2k + 2)) (π/2) ≤ W k` on the partial Wallis products
(`Real.Wallis.le_W`) gives the classical upper bound
`C(2n, n) ≤ 4 ^ n / √(π n)` for the central binomial coefficient when `n ≠ 0`
(`Nat.centralBinom_mul_sqrt_pi_mul_le_four_pow`), sharp as `n → ∞`. For every row `n ≠ 0` it
gives the bound `C(n, ⌊n/2⌋) ≤ 2 ^ n √(2 / (π n))` for the largest binomial coefficient
(`Nat.choose_middle_mul_sqrt_pi_mul_div_two_le_two_pow`), which is the constant in Reusken's
smoothing estimate. Both are stated without division, and then hold for every `n`.

They sharpen the elementary bounds `Nat.centralBinom_mul_sqrt_le_four_pow` (for `n ≥ 1`) and
`Nat.choose_middle_mul_sqrt_le_two_pow` (for `n ≥ 2`), which have `√(2n + 1)` and `√(n + 1)` in
place of `√(π n)` and `√(π n / 2)`.

## Main results

* `Nat.centralBinom_mul_sqrt_pi_mul_le_four_pow`: `C(2n, n) √(π n) ≤ 4 ^ n`.
* `Nat.choose_middle_mul_sqrt_pi_mul_div_two_le_two_pow`: `C(n, n / 2) √(π n / 2) ≤ 2 ^ n`.

## References

* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed., Springer,
  2016, proof of Theorem 11.30, where the middle binomial bound enters Reusken's estimate.
-/

public section

open Real

namespace Nat

/-- The partial Wallis products bound the squared central binomial coefficient:
`C(2n, n)² (2n + 1)² π ≤ 4 (n + 1) 16 ^ n`. -/
theorem centralBinom_sq_mul_sq_mul_pi_le (n : ℕ) :
    (n.centralBinom : ℝ) ^ 2 * (2 * n + 1) ^ 2 * π ≤ 4 * (n + 1) * 16 ^ n := by
  have hfac : (n.centralBinom : ℝ) * n ! * n ! = (2 * n)! := by
    have h := choose_mul_factorial_mul_factorial (le_mul_of_one_le_left n.zero_le one_le_two)
    rw [show 2 * n - n = n by omega, ← centralBinom_eq_two_mul_choose] at h
    exact_mod_cast h
  have hW := Wallis.le_W n
  rw [Wallis.W_eq_factorial_ratio, ← hfac, pow_mul, show (2 : ℝ) ^ 4 = 16 by norm_num] at hW
  have hn : (0 : ℝ) < n ! := mod_cast n.factorial_pos
  have hc : (0 : ℝ) < n.centralBinom := mod_cast n.centralBinom_pos
  rw [show (16 : ℝ) ^ n * n ! ^ 4 / ((n.centralBinom * n ! * n !) ^ 2 * (2 * n + 1)) =
      16 ^ n / (n.centralBinom ^ 2 * (2 * n + 1)) by field_simp, _root_.div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)] at hW
  linarith

/-- **The Wallis bound on the central binomial coefficient**: `C(2n, n) √(π n) ≤ 4 ^ n`, that is,
`C(2n, n) ≤ 4 ^ n / √(π n)` for `n ≠ 0`. -/
theorem centralBinom_mul_sqrt_pi_mul_le_four_pow (n : ℕ) :
    (n.centralBinom : ℝ) * √(π * n) ≤ 4 ^ n := by
  have h := centralBinom_sq_mul_sq_mul_pi_le n
  have h4 : (4 : ℝ) * n * (n + 1) ≤ (2 * n + 1) ^ 2 := by nlinarith
  have h16 : (16 : ℝ) ^ n = (4 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, sq_sqrt (by positivity), ← h16]
  nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ n.centralBinom ^ 2 * π)]

/-- **The largest binomial coefficient** of the row `n` satisfies `C(n, n / 2) √(π n / 2) ≤ 2 ^ n`,
that is, `C(n, n / 2) ≤ 2 ^ n √(2 / (π n))` for `n ≠ 0`. -/
theorem choose_middle_mul_sqrt_pi_mul_div_two_le_two_pow (n : ℕ) :
    (n.choose (n / 2) : ℝ) * √(π * n / 2) ≤ 2 ^ n := by
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · have h := centralBinom_mul_sqrt_pi_mul_le_four_pow m
    rw [centralBinom_eq_two_mul_choose] at h
    rw [show 2 * m / 2 = m by omega, pow_mul]
    push_cast
    convert h using 3
    · ring
    · norm_num
  · have h := centralBinom_mul_sqrt_pi_mul_le_four_pow (m + 1)
    rw [show (2 * m + 1) / 2 = m by omega]
    have hs : √(π * ↑(2 * m + 1) / 2) ≤ √(π * ↑(m + 1)) := by
      gcongr
      push_cast
      linarith [pi_pos]
    calc ((2 * m + 1).choose m : ℝ) * √(π * ↑(2 * m + 1) / 2)
        ≤ ((2 * m + 1).choose m : ℝ) * √(π * ↑(m + 1)) := by gcongr
      _ ≤ 2 ^ (2 * m + 1) := by
        rw [centralBinom_succ_eq_two_mul_choose, pow_succ] at h
        push_cast at h ⊢
        rw [pow_succ, pow_mul]
        norm_num
        linarith

end Nat
