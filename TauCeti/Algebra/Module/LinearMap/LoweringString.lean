/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.Algebra.Algebra.Basic

/-!
# Lowering a string of vectors

Let `A`, `L` and `S` be operators with `L A = χ A L + 1 - S²` and `S A = χ A S`. If
`χ A (L x) = 0`, for example if `L x = 0`, and `S x = s x`, then `L` maps `Aⁿ⁺¹ x` to a multiple of
`Aⁿ x`, and this file computes the factor. This is the rank-one calculation for a skew derivation
`L`, the braided adjoint action `A` of a generator, and the scaling `S` by a bicharacter.

## Main results

* `TauCeti.lower_iterate_succ`: `L (Aⁿ⁺¹ x) = (1 + χ + ⋯ + χⁿ) (1 - s² χⁿ) Aⁿ x`.
-/

public section

open Finset

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The recursion of the lowering coefficients `(1 + χ + ⋯ + χⁿ) (1 - s² χⁿ)`. -/
private theorem lowering_coeff_succ (χ s : R) (n : ℕ) :
    χ * ((∑ k ∈ range (n + 1), χ ^ k) * (1 - s ^ 2 * χ ^ n)) + 1 -
        χ ^ (n + 1) * s * (χ ^ (n + 1) * s) =
      (∑ k ∈ range (n + 1 + 1), χ ^ k) * (1 - s ^ 2 * χ ^ (n + 1)) := by
  have h : ∑ k ∈ range (n + 1), χ ^ k + χ ^ (n + 1) = χ * ∑ k ∈ range (n + 1), χ ^ k + 1 := by
    rw [← sum_range_succ, geom_sum_succ]
  rw [sum_range_succ _ (n + 1)]
  linear_combination -h

/-- **Lowering a string.** Let `L (A y) = χ A (L y) + y - S (S y)` and `S (A y) = χ A (S y)` for
all `y`. If `χ A (L x) = 0`, for example if `L x = 0`, and `S x = s x`, then
`L (Aⁿ⁺¹ x) = (1 + χ + ⋯ + χⁿ) (1 - s² χⁿ) Aⁿ x`. -/
theorem lower_iterate_succ {A L S : M →ₗ[R] M} {χ s : R}
    (hLA : ∀ y, L (A y) = χ • A (L y) + y - S (S y)) (hSA : ∀ y, S (A y) = χ • A (S y))
    {x : M} (hL : χ • A (L x) = 0) (hS : S x = s • x) (n : ℕ) :
    L (A^[n + 1] x) =
      ((∑ k ∈ range (n + 1), χ ^ k) * (1 - s ^ 2 * χ ^ n)) • A^[n] x := by
  have hSn (n : ℕ) : S (A^[n] x) = (χ ^ n * s) • A^[n] x := by
    have h : S * A = χ • (A * S) :=
      LinearMap.ext fun y => by simpa only [mul_apply_eq_comp, LinearMap.smul_apply] using hSA y
    simpa [pow_apply_eq_iterate, hS, smul_smul] using
      LinearMap.congr_fun (mul_pow_of_mul_eq_smul_mul h n) x
  induction n with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero_apply, hLA, hL, hS,
      map_smul, sum_range_one, pow_zero]
    module
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ (n + 1), hLA, ih, map_smul,
      ← Function.iterate_succ_apply' A, hSn, map_smul, hSn, ← lowering_coeff_succ]
    module

end TauCeti
