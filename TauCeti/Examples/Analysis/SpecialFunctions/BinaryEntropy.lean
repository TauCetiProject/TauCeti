/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.NormNum
import TauCeti.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Regression examples: the binomial mode bound

At the boundary rates the binomial law is a point mass: at `p = 0` all trials fail (`s = 0`), and at
`p = 1` all succeed (`s = n`), so the probability at the mode is `1`. With no trials (`n = 0`) every
rate gives `s = 0`. At `n = 4` and `p = 1/2` the mode `s = 2` has probability `6 / 16`, at least
`1 / 5`.
-/

open TauCeti

-- At rate `0` the mode is `0` successes, with probability `1`.
example (n : ℕ) : 1 ≤ ((n : ℝ) + 1) * (n.choose 0 * (0 : ℝ) ^ 0 * (1 - 0) ^ (n - 0)) :=
  one_le_succ_mul_choose_mul_pow_mul_pow (by norm_num) (by simp)

-- At rate `1` the mode is `n` successes, with probability `1`.
example (n : ℕ) : 1 ≤ ((n : ℝ) + 1) * (n.choose n * (1 : ℝ) ^ n * (1 - 1) ^ (n - n)) :=
  one_le_succ_mul_choose_mul_pow_mul_pow le_rfl (by simp)

-- With no trials, every rate has mode `0`.
example (p : ℝ) (hp : p ≤ 1) :
    1 ≤ (((0 : ℕ) : ℝ) + 1) * ((0 : ℕ).choose 0 * p ^ 0 * (1 - p) ^ (0 - 0)) :=
  one_le_succ_mul_choose_mul_pow_mul_pow hp (by simp)

-- At `n = 4` and `p = 1/2` the mode `2` has probability `6 / 16 ≥ 1 / 5`.
example : 1 ≤ (((4 : ℕ) : ℝ) + 1) * ((4 : ℕ).choose 2 * (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2) ^ (4 - 2)) :=
  one_le_succ_mul_choose_mul_pow_mul_pow (by norm_num) (by norm_num)
