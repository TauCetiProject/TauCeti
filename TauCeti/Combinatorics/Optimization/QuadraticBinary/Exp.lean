/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic

/-!
# Exponentials of linear forms over binary configurations

For a linear form `z ↦ ∑ i, bit z i * x i` in the `{0, 1}` encoding of configurations
`z : σ → Bool`, the exponential weight `exp (∑ i, bit z i * x i)` factors over the units. Summed
over all configurations it gives `∏ i, (1 + exp (x i))`, and normalised by that sum it is a
product of logistic probabilities `sigmoid (±x i)`. These are the partition function and the
law of independent binary units in an external field, as in the layers of a restricted
Boltzmann machine.

## Main results

* `TauCeti.sum_exp_sum_bit_mul`: `∑ z, exp (∑ i, bit z i * x i) = ∏ i, (1 + exp (x i))`.
* `TauCeti.prod_sigmoid_ite_eq_exp_div`: `∏ i, sigmoid (±x i)` is the normalised weight
  `exp (∑ i, bit z i * x i) / ∏ i, (1 + exp (x i))`.
-/

public section

open Real

namespace TauCeti

variable {σ : Type*} [Fintype σ]

/-- Summing the exponential of a linear form over all `{0, 1}` configurations factors over the
units, each contributing `1 + exp (x i)`. -/
theorem sum_exp_sum_bit_mul [DecidableEq σ] (x : σ → ℝ) :
    ∑ z : σ → Bool, exp (∑ i, bit z i * x i) = ∏ i, (1 + exp (x i)) := by
  have h := Fintype.prod_sum fun i (b : Bool) ↦ exp ((if b then 1 else 0) * x i)
  simp only [Fintype.sum_bool, ↓reduceIte, one_mul, Bool.false_eq_true, zero_mul, exp_zero] at h
  simp_rw [exp_sum, bit_def, ← h]
  exact Finset.prod_congr rfl fun i _ ↦ add_comm _ _

/-- A product of logistic probabilities is a normalised Boltzmann weight:
`∏ i, sigmoid (±x i) = exp (∑ i, bit z i * x i) / ∏ i, (1 + exp (x i))`, with sign `+` where
`z i` is true. -/
theorem prod_sigmoid_ite_eq_exp_div (x : σ → ℝ) (z : σ → Bool) :
    ∏ i, sigmoid (if z i then x i else -x i) =
      exp (∑ i, bit z i * x i) / ∏ i, (1 + exp (x i)) := by
  rw [eq_div_iff (Finset.prod_ne_zero_iff.2 fun i _ ↦ by positivity), ← Finset.prod_mul_distrib,
    exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [bit_def, sigmoid_def]
  cases z i
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, zero_mul, exp_zero]
    field_simp
  · simp only [↓reduceIte, exp_neg, one_mul]
    field_simp
    ring

end TauCeti
