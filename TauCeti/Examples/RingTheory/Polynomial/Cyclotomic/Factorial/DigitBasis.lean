/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Polynomial.Cyclotomic.Factorial.DigitBasis

/-!
# The truncated digit space: reference values

Modulo `P_2 = (1 - q) (1 - q ^ 2)` the digit basis is `1`, `1 - q` and `q (1 - q)`, the classes of
`q ^ k P_n` for `k ≤ n < 2`. The coordinates of a class are the coefficients of its digits:
`q = 1 - (1 - q)` has coordinates `[1, -1, 0]`, `q ^ 2 = 1 - (1 + q) (1 - q)` has `[1, -1, -1]`,
and `1 - q = P_1` has `[0, 1, 0]`. The rank `N (N + 1) / 2` of `ℤ[q]/(P_N)` is `0`, `1` and `3` for
`N = 0, 1, 2`. Adding a multiple of `P_2` of any degree to `q` does not change its digit vector.
-/

open Finset Polynomial TauCeti

namespace TauCeti.Examples

/-- Modulo `P_2` the digit basis is `1`, `1 - q`, `q (1 - q)`. -/
example : factorialDigitBasis ℤ 2 ⟨0, 0⟩ = AdjoinRoot.mk _ 1 ∧
    factorialDigitBasis ℤ 2 ⟨1, 0⟩ = AdjoinRoot.mk _ (1 - X) ∧
    factorialDigitBasis ℤ 2 ⟨1, 1⟩ = AdjoinRoot.mk _ (X * (1 - X)) := by
  simp [factorialDigitBasis_apply, factorialPoly_zero, factorialPoly_one]

/-- Modulo `P_2`, `q = 1 - (1 - q)` has digit coordinates `[1, -1, 0]`. -/
example : (factorialDigitBasis ℤ 2).repr (AdjoinRoot.mk _ X) ⟨0, 0⟩ = 1 ∧
    (factorialDigitBasis ℤ 2).repr (AdjoinRoot.mk _ X) ⟨1, 0⟩ = -1 ∧
    (factorialDigitBasis ℤ 2).repr (AdjoinRoot.mk _ X) ⟨1, 1⟩ = 0 := by
  have h : (X : ℤ[X]) = ∑ i ∈ range 2, (if i = 0 then 1 else -1) * factorialPoly ℤ i := by
    simp [Finset.sum_range_succ, factorialPoly_zero, factorialPoly_one]
  have hd (n : ℕ) :
      X.factorialDigit n = if n < 2 then (if n = 0 then 1 else -1 : ℤ[X]) else 0 := by
    rw [h]
    exact factorialDigit_sum_mul_factorialPoly (fun m hm ↦ by interval_cases m <;> simp) n
  refine ⟨?_, ?_, ?_⟩ <;> rw [factorialDigitBasis_repr_mk, hd] <;> simp [coeff_one]

/-- Modulo `P_2`, `q ^ 2 = 1 - (1 + q) (1 - q)` has digit coordinates `[1, -1, -1]`. -/
example : (factorialDigitBasis ℤ 2).repr (AdjoinRoot.mk _ (X ^ 2)) ⟨0, 0⟩ = 1 ∧
    (factorialDigitBasis ℤ 2).repr (AdjoinRoot.mk _ (X ^ 2)) ⟨1, 0⟩ = -1 ∧
    (factorialDigitBasis ℤ 2).repr (AdjoinRoot.mk _ (X ^ 2)) ⟨1, 1⟩ = -1 := by
  have h : (X ^ 2 : ℤ[X]) =
      ∑ i ∈ range 2, (if i = 0 then 1 else -1 - X) * factorialPoly ℤ i := by
    simp [Finset.sum_range_succ, factorialPoly_zero, factorialPoly_one]
    ring
  have hd (n : ℕ) :
      (X ^ 2 : ℤ[X]).factorialDigit n = if n < 2 then (if n = 0 then 1 else -1 - X) else 0 := by
    rw [h]
    refine factorialDigit_sum_mul_factorialPoly (fun m hm ↦ ?_) n
    interval_cases m
    · simp
    · simp only [one_ne_zero, ↓reduceIte, Nat.cast_one]
      compute_degree!
  refine ⟨?_, ?_, ?_⟩ <;> rw [factorialDigitBasis_repr_mk, hd] <;> simp [coeff_X, coeff_one]

/-- Modulo `P_2`, `1 - q = P_1` has digit coordinates `[0, 1, 0]`. -/
example : (factorialDigitBasis ℤ 2).repr (AdjoinRoot.mk _ (1 - X)) ⟨0, 0⟩ = 0 ∧
    (factorialDigitBasis ℤ 2).repr (AdjoinRoot.mk _ (1 - X)) ⟨1, 0⟩ = 1 ∧
    (factorialDigitBasis ℤ 2).repr (AdjoinRoot.mk _ (1 - X)) ⟨1, 1⟩ = 0 := by
  have hd (n : ℕ) : (1 - X : ℤ[X]).factorialDigit n = if n = 1 then 1 else 0 := by
    simpa [factorialPoly_one] using factorialDigit_factorialPoly (R := ℤ) 1 n
  refine ⟨?_, ?_, ?_⟩ <;> rw [factorialDigitBasis_repr_mk, hd] <;> simp [coeff_one]

/-- The rank `N (N + 1) / 2` of `ℤ[q]/(P_N)` is `0`, `1` and `3` for `N = 0, 1, 2`. -/
example : Module.finrank ℤ (AdjoinRoot (factorialPoly ℤ 0)) = 0 ∧
    Module.finrank ℤ (AdjoinRoot (factorialPoly ℤ 1)) = 1 ∧
    Module.finrank ℤ (AdjoinRoot (factorialPoly ℤ 2)) = 3 :=
  ⟨finrank_adjoinRoot_factorialPoly 0, finrank_adjoinRoot_factorialPoly 1,
    finrank_adjoinRoot_factorialPoly 2⟩

/-- Adding a multiple of `P_2` of any degree to `q` does not change its digit vector. -/
example :
    factorialDigitVector ℤ 2 (X + factorialPoly ℤ 2 * X ^ 7) = factorialDigitVector ℤ 2 X := by
  rw [map_add, add_eq_left, ← LinearMap.mem_ker, ker_factorialDigitVector]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end TauCeti.Examples
