/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-! # Finite Gram contractions -/

public section

open Matrix

/-- Pairing an entrywise Gram array with a weight vector twice gives the sum of squares of
the weighted coordinate sums. -/
theorem Matrix.sum_gram_mul_mul_eq_sum_sq {J K R : Type*} [Fintype J] [Fintype K]
    [CommSemiring R] (F : J → K → R) (u : J → R) :
    (∑ i, ∑ j, (∑ k, F i k * F j k) * u i * u j) =
      ∑ k, (∑ i, F i k * u i) ^ 2 := by
  let X : Matrix K J R := Matrix.of fun k i ↦ F i k
  have h : u ⬝ᵥ (Xᵀ * X) *ᵥ u = ∑ k, (∑ i, F i k * u i) ^ 2 := by
    simpa only [one_smul, one_mul, Matrix.mulVec, dotProduct, Matrix.of_apply, X] using
      (Matrix.dotProduct_smul_transpose_mul_self_mulVec X (1 : R) u)
  rw [← h]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    X, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ac_rfl
