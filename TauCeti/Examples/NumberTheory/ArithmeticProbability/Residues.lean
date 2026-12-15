/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticProbability.Residues

/-!
# Examples of residue laws

All examples use the uniform probability measure on `{1, …, N}`.

* For `N = 5` and `d = 3` the residues `0`, `1`, `2` have probabilities `1 / 5`, `2 / 5`, `2 / 5`:
  the residues `1` and `2` are heavy because the sample starts at `1`, not at `0`. Their absolute
  errors against `1 / 3` sum to `4 / 15`, and the heavy residues together are hit with probability
  `4 / 5`, exceeding their uniform share `2 / 3` by `2 / 15`, the maximal discrepancy of an event.
* For `N = 2` and `d = 5` the absolute errors sum to `6 / 5`, more than `1`.
* For `N = 6` and `d = 3` the sample covers a complete period and every residue has probability
  `1 / 3`.
-/

open MeasureTheory TauCeti.Probability

-- For `N = 5` the residue `0` modulo `3` is hit only at `3`.
example : (empiricalMeasure (· + 1) 4 : Measure ℕ).real {n | (n : ZMod 3) = 0} = 1 / 5 := by
  rw [empiricalMeasure_add_one_real_natCast_eq, show ((0 : ZMod 3) - 1).val = 2 by decide]
  norm_num

-- For `N = 5` the residue `1` modulo `3` is hit at `1` and `4`.
example : (empiricalMeasure (· + 1) 4 : Measure ℕ).real {n | (n : ZMod 3) = 1} = 2 / 5 := by
  rw [empiricalMeasure_add_one_real_natCast_eq, show ((1 : ZMod 3) - 1).val = 0 by decide]
  norm_num

-- For `N = 5` the residue `2` modulo `3` is hit at `2` and `5`.
example : (empiricalMeasure (· + 1) 4 : Measure ℕ).real {n | (n : ZMod 3) = 2} = 2 / 5 := by
  rw [empiricalMeasure_add_one_real_natCast_eq, show ((2 : ZMod 3) - 1).val = 1 by decide]
  norm_num

-- For `N = 5` and `d = 3` the absolute errors sum to `4 / 15`.
example : ∑ a : ZMod 3,
    |(empiricalMeasure (· + 1) 4 : Measure ℕ).real {n | (n : ZMod 3) = a} - (3 : ℝ)⁻¹| =
      4 / 15 := by
  rw [show (3 : ℝ)⁻¹ = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
    sum_abs_empiricalMeasure_add_one_real_natCast_eq_sub_inv]
  norm_num

-- For `N = 2` and `d = 5` the absolute errors sum to `6 / 5 = 2 * (1 - 2 / 5)`.
example : ∑ a : ZMod 5,
    |(empiricalMeasure (· + 1) 1 : Measure ℕ).real {n | (n : ZMod 5) = a} - (5 : ℝ)⁻¹| =
      6 / 5 := by
  rw [show (5 : ℝ)⁻¹ = ((5 : ℕ) : ℝ)⁻¹ by norm_num,
    sum_abs_empiricalMeasure_add_one_real_natCast_eq_sub_inv]
  norm_num

-- For `N = 5` the heavy residues `1` and `2` modulo `3` are hit with probability `4 / 5`.
example : (empiricalMeasure (· + 1) 4 : Measure ℕ).real {n | ((n : ZMod 3) - 1).val < 2} =
    4 / 5 := by
  have h := empiricalMeasure_add_one_real_val_natCast_sub_one_lt_sub_div (d := 3) 4
  simp only [Nat.reduceAdd, Nat.reduceMod] at h
  generalize (empiricalMeasure (· + 1) 4 : Measure ℕ).real _ = x at h ⊢
  norm_num at h
  linarith

-- For `N = 6` the sample covers a complete period modulo `3`.
example (a : ZMod 3) :
    (empiricalMeasure (· + 1) 5 : Measure ℕ).real {n | (n : ZMod 3) = a} = 1 / 3 := by
  rw [empiricalMeasure_add_one_real_natCast_eq_of_dvd (by norm_num), one_div]
  norm_num
