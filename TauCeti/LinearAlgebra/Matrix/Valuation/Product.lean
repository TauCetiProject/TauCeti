/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Strict valuation bounds for matrix products

A strict bound on the terms of a matrix-product entry bounds the entry itself by the ultrametric
inequality. This makes strict entrywise bounds stable under left and right multiplication by
integral matrices, as in a change of coordinates for a congruence subgroup.
-/

public section

namespace Valuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀]

/-- An entry of a matrix product is strictly below a positive valuation bound if each term in
that entry is strictly below it. The bound is positive so the statement covers an empty sum. -/
theorem map_mul_apply_lt {m n p : Type*} [Fintype n] (v : Valuation R Γ₀)
    (A : Matrix m n R) (B : Matrix n p R) (i : m) (j : p) {c : Γ₀} (hc : 0 < c)
    (h : ∀ k, v (A i k) * v (B k j) < c) : v ((A * B) i j) < c := by
  rw [Matrix.mul_apply]
  exact v.map_sum_lt' hc fun k _ ↦ by simpa only [map_mul] using h k

/-- Multiplying a matrix on both sides by integral matrices preserves its strict valuation bound.
For a single output entry, only the corresponding row and column of the outer factors are needed. -/
theorem map_mul_mul_apply_lt_of_le_one {m n p q : Type*} [Fintype n] [Fintype p]
    (v : Valuation R Γ₀) (A : Matrix m n R) (B : Matrix n p R) (C : Matrix p q R)
    (i : m) (j : q) {c : Γ₀} (hc : 0 < c) (hA : ∀ k, v (A i k) ≤ 1)
    (hB : ∀ k l, v (B k l) < c) (hC : ∀ l, v (C l j) ≤ 1) : v ((A * B * C) i j) < c := by
  refine v.map_mul_apply_lt (A * B) C i j hc fun l ↦
    (mul_le_of_le_one_right' (hC l)).trans_lt (v.map_mul_apply_lt A B i l hc fun k ↦ ?_)
  exact (mul_le_of_le_one_left' (hA k)).trans_lt (hB k l)

end Valuation

end
