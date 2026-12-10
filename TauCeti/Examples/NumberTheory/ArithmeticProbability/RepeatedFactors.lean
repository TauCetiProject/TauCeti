/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticProbability.RepeatedFactors
import Mathlib.Tactic.Simproc.Factors

/-!
# Examples of repeated prime factors

The examples use `D(n) = Ω n - ω n` with casts to `ℝ` before the subtraction.

* `D(0) = D(1) = 0`.
* `D(72) = 3`: the exponents are `3` at `2` and `2` at `3`.
* The repeated powers of `2` in `12` that lie in `[2, 12]` are `2 ^ 2` only, and no power `3 ^ j`
  with `j ≥ 2` divides `12`. In `8` the repeated powers of `2` are `2 ^ 2` and `2 ^ 3`.
* For the composite base `4`, the power `4 ^ 2` divides `16`, but `Nat.factorization 16 4 = 0`.
  Thus the count of repeated powers needs a prime base.
* Under the uniform probability measure on `{1, 2, 3, 4}` the mean of `D` is `1 / 4`. On
  `{1, ..., 12}` it is `5 / 12`.
-/

open Finset ArithmeticFunction MeasureTheory TauCeti.Probability
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

example : (Ω 0 : ℝ) - ω 0 = 0 ∧ (Ω 1 : ℝ) - ω 1 = 0 := by
  simp

example : (Ω 72 : ℝ) - ω 72 = 3 := by
  norm_num [cardDistinctFactors_eq_length_dedup_primeFactorsList, cardFactors_apply,
    Nat.primeFactorsList_ofNat]

example : ∑ j ∈ Icc 2 12, (if 2 ^ j ∣ 12 then 1 else 0 : ℕ) = 1 := by decide

example : ∑ j ∈ Icc 2 12, (if 3 ^ j ∣ 12 then 1 else 0 : ℕ) = 0 := by decide

example : ∑ j ∈ Icc 2 8, (if 2 ^ j ∣ 8 then 1 else 0 : ℕ) = 2 := by decide

example : ∑ j ∈ Icc 2 16, (if 4 ^ j ∣ 16 then 1 else 0 : ℕ) = 1 ∧
    Nat.factorization 16 4 = 0 :=
  ⟨by decide, Nat.factorization_eq_zero_of_not_prime 16 (by decide)⟩

example : ∫ n, ((Ω n : ℝ) - ω n) ∂(empiricalMeasure (· + 1) 3 : Measure ℕ) = 1 / 4 := by
  rw [integral_empiricalMeasure_add_one_cardFactors_sub_cardDistinctFactors,
    (by decide : Nat.primesLE (3 + 1) = {2, 3}),
    (by decide : Icc 2 (3 + 1) = ({2, 3, 4} : Finset ℕ))]
  norm_num

example : ∫ n, ((Ω n : ℝ) - ω n) ∂(empiricalMeasure (· + 1) 11 : Measure ℕ) = 5 / 12 := by
  rw [integral_empiricalMeasure_add_one_cardFactors_sub_cardDistinctFactors]
  simp_rw [← sum_div, ← Nat.cast_sum]
  have h : ∑ p ∈ Nat.primesLE 12, ∑ j ∈ Icc 2 12, 12 / p ^ j = 5 := by decide
  simp only [Nat.reduceAdd, h]
  norm_num
