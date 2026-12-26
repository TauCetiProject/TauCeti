/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import TauCeti.Data.Nat.Choose.Binomial.Mode

/-!
# Regression examples: the mode of the binomial law

At the boundary rates the binomial law is a point mass: at `p = 0` all trials fail, and at `p = 1`
all succeed, so the probability at the mode is `1`. With no trials the only outcome has probability
`1` at every rate. The bound applies at modes whose mean `n p` is not an integer: `Bin(4, 1/3)` has
mean `4/3` and mode `1`, of probability `32 / 81 ≥ 1 / 5`. At `n = 4` and `p = 1/2` the mode `2` has
probability `6 / 16 ≥ 1 / 5`. The bound holds in any ordered commutative ring, for instance at
the rational rate `1/3`.
-/

open TauCeti

-- At rate `0` the mode is `0` successes, with probability `1`.
example (n : ℕ) : 1 ≤ ((n : ℝ) + 1) * ((0 : ℝ) ^ 0 * (1 - 0) ^ (n - 0) * n.choose 0) :=
  one_le_add_one_mul_binomial_of_mem_Icc (Nat.zero_le n) (by simp)

-- At rate `1` the mode is `n` successes, with probability `1`.
example (n : ℕ) : 1 ≤ ((n : ℝ) + 1) * ((1 : ℝ) ^ n * (1 - 1) ^ (n - n) * n.choose n) :=
  one_le_add_one_mul_binomial_of_mem_Icc le_rfl (by simp)

-- With no trials the only outcome has probability `1`, at every rate.
example (p : ℝ) : 1 ≤ (((0 : ℕ) : ℝ) + 1) * (p ^ 0 * (1 - p) ^ (0 - 0) * (0 : ℕ).choose 0) := by
  simp

-- `Bin(4, 1/3)` has mean `4/3` and mode `1`, with probability at least `1 / 5`.
example : 1 ≤ (((4 : ℕ) : ℝ) + 1) * ((1 / 3 : ℝ) ^ 1 * (1 - 1 / 3) ^ (4 - 1) * (4 : ℕ).choose 1) :=
  one_le_add_one_mul_binomial_of_mem_Icc (by norm_num) (by norm_num)

-- At `n = 4` and `p = 1/2` the mode `2` has probability `6 / 16 ≥ 1 / 5`.
example : 1 ≤ (((4 : ℕ) : ℝ) + 1) * ((1 / 2 : ℝ) ^ 2 * (1 - 1 / 2) ^ (4 - 2) * (4 : ℕ).choose 2) :=
  one_le_add_one_mul_binomial_of_mem_Icc (by norm_num) (by norm_num)

-- Over `ℚ`, without casting to `ℝ`: `Bin(4, 1/3)` has mode `1`.
example : 1 ≤ (((4 : ℕ) : ℚ) + 1) * ((1 / 3 : ℚ) ^ 1 * (1 - 1 / 3) ^ (4 - 1) * (4 : ℕ).choose 1) :=
  one_le_add_one_mul_binomial_of_mem_Icc (by norm_num) (by norm_num)
