/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.NormNum
import TauCeti.Probability.PopulationSampling.Concentration

/-!
# Regression examples: sampling without replacement

The event that the selected subset has a property true of every subset has probability `1`, the
total of the weights `p ^ #T (1 - p) ^ (#P - #T)` by the binomial theorem. Each element is selected
with probability `p`.

For the four-element set `range 4`, sampling half of it (`r = 2`, so `s = 2`), with `E = {0}`,
`η = 1/4` and `γ = 1/4`, the two-element subsets meeting `E` in at least `1` element are those
containing `0`; there are `3`, within the bound `5 · exp (-1/8) · 6`.

The sample size need not divide the size of the set: the bound applies to the two-element subsets of
`range 5`.
-/

open Finset MeasureTheory TauCeti unitInterval

-- The weights of all the subsets add up to `1`, the probability of the always-true event.
example (P : Finset ℕ) (p : I) :
    (bernoulliPi P p).real {x | (fun _ => True) (selected P x)} = 1 := by
  refine (bernoulliPi_real_setOf P p fun _ => True).trans ?_
  rw [filter_true_of_mem fun _ _ => trivial, sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]

-- Each element is selected with probability `p`.
example (P : Finset ℕ) (p : I) (i : P) : (bernoulliPi P p).real {x | x i = true} = p :=
  bernoulliPi_real_setOf_apply_eq_true P p i

-- Sampling half of `range 4`, the subsets counted are the three containing `0`.
example : #(((range 4).powersetCard (#(range 4) / 2)).filter
    fun S => ((1 / 4 : ℝ) + 1 / 4) * (#(range 4) / 2 : ℕ) ≤ #(S ∩ {0})) = 3 := by
  have h (S : Finset ℕ) :
      ((1 / 4 : ℝ) + 1 / 4) * (#(range 4) / 2 : ℕ) ≤ #(S ∩ {0}) ↔ 1 ≤ #(S ∩ {0}) := by
    rw [← Nat.cast_le (α := ℝ)]
    norm_num
  simp only [h]
  decide

-- The bound for these subsets.
example : (#(((range 4).powersetCard (#(range 4) / 2)).filter
      fun S => ((1 / 4 : ℝ) + 1 / 4) * (#(range 4) / 2 : ℕ) ≤ #(S ∩ {0})) : ℝ) ≤
    (#(range 4) + 1) * Real.exp (-2 * (1 / 4) ^ 2 * #(range 4) / 2 ^ 2) *
      (#(range 4)).choose (#(range 4) / 2) :=
  card_filter_powersetCard_div_le_mul_exp_mul_choose (by decide) (by norm_num) (by norm_num)

-- The sample size need not divide the size of the set.
example : (#(((range 5).powersetCard 2).filter
      fun S => ((1 / 5 : ℝ) + 3 / 10) * (2 : ℕ) ≤ #(S ∩ {0})) : ℝ) ≤
    (#(range 5) + 1) * Real.exp (-2 * (3 / 10) ^ 2 * (2 : ℕ) ^ 2 / #(range 5)) *
      (#(range 5)).choose 2 :=
  card_filter_powersetCard_le_mul_exp_mul_choose 2 (by norm_num) (by norm_num)
