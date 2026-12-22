/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Factorial

import Mathlib.Tactic.Module
import TauCeti.Algebra.Algebra.SkewCommute

/-!
# Moving an element past a quantum divided power, with an additional term

Let `u x = a x u + y` in an algebra over a field, where `y x = b x y`. This file computes
`u x^(n + 1)` for the quantum divided powers `x^(n) = xⁿ / [n]_q!`. For `y = 0` the formula is
`TauCeti.mul_quantumDividedPower_of_mul_eq_smul_mul`.

## Main results

* `TauCeti.mul_quantumDividedPower_succ_of_mul_eq_smul_mul_add`: the formula for `u x^(n + 1)`.
* `TauCeti.quantumDividedPower_succ`: `x^(n + 1) = [n + 1]_q⁻¹ x x^(n)`, for every `q`.
* `TauCeti.sum_range_zpow_neg_two_pow_eq_zpow_neg_mul_quantumInteger`: the value
  `∑ k ≤ n, q^(-2k) = q⁻ⁿ [n + 1]_q` of the coefficient sum for `a = q⁻²` and `b = 1`.
-/

public section

open Finset

namespace TauCeti

/-- `x^(n + 1) = [n + 1]_q⁻¹ x x^(n)` for every `q`: if `[n + 1]_q! = 0`, both sides are `0`. -/
theorem quantumDividedPower_succ {K A : Type*} [Field K] [Semiring A] [Algebra K A] (q : K) (x : A)
    (n : ℕ) : quantumDividedPower q x (n + 1) =
      (quantumInteger q ((n : ℤ) + 1))⁻¹ • (x * quantumDividedPower q x n) := by
  simp only [quantumDividedPower_def, quantumFactorial_succ, pow_succ', mul_smul_comm, smul_smul,
    mul_inv_rev]

/-- Commuting an element past a quantum divided power under `u x = a • (x u) + y` and
`y x = b • (x y)`: the extra term is `(∑ k ≤ n, a ^ k * b ^ (n - k)) / [n + 1]_q • (x^(n) y)`. -/
theorem mul_quantumDividedPower_succ_of_mul_eq_smul_mul_add {K A : Type*} [Field K] [Semiring A]
    [Algebra K A] (q : K) {a b : K} {u x y : A}
    (h : u * x = a • (x * u) + y) (hy : y * x = b • (x * y)) (n : ℕ) :
    u * quantumDividedPower q x (n + 1) = a ^ (n + 1) • (quantumDividedPower q x (n + 1) * u) +
      ((∑ k ∈ range (n + 1), a ^ k * b ^ (n - k)) / quantumInteger q (n + 1)) •
        (quantumDividedPower q x n * y) := by
  simp only [quantumDividedPower_def, mul_smul_comm, smul_mul_assoc, quantumFactorial_succ,
    mul_pow_succ_of_mul_eq_smul_mul_add h hy, mul_inv]
  module

/-- `∑ k ≤ n, q^(-2k) = q⁻ⁿ [n + 1]_q`, the form of
`sum_range_pow_two_mul_eq_pow_mul_quantumInteger` with negative exponents. -/
theorem sum_range_zpow_neg_two_pow_eq_zpow_neg_mul_quantumInteger {K : Type*} [Field K] {q : K}
    (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), (q ^ (-2 : ℤ)) ^ k = q ^ (-n : ℤ) * quantumInteger q ((n : ℤ) + 1) := by
  have hq' : q⁻¹ - q⁻¹⁻¹ ≠ 0 := by rwa [inv_inv, ← neg_sub, neg_ne_zero]
  have h := sum_range_pow_two_mul_eq_pow_mul_quantumInteger hq' n
  rw [quantumInteger_inv, inv_pow, ← zpow_natCast, ← zpow_neg] at h
  rw [← h]
  refine sum_congr rfl fun k _ => ?_
  rw [pow_mul, inv_pow, zpow_neg, zpow_ofNat]

end TauCeti
