/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Neighbouring degrees in complex shapes

Mathlib computes the degree below `n` in the shape `ComplexShape.down ℕ` separately for `n = 0`
(`ChainComplex.next_nat_zero`) and for a successor (`ChainComplex.next_nat_succ`). Since
subtraction on `ℕ` is truncated, both cases are the single formula `n - 1`
(`ChainComplex.next_nat`), which lets statements about a degree `n` of a chain complex name its
neighbour without splitting on `n`.

In the shape `ComplexShape.up' v`, whose differentials raise the degree by `v`, the degree `i`
precedes `j` exactly when `i + v = j`; `ComplexShape.prev_up'` and `ComplexShape.next_up'` state
the resulting values of `ComplexShape.prev` and `ComplexShape.next` directly from this equation.
-/

public section

/-- The degree below `n` in a chain complex indexed by `ℕ` is `n - 1`, also for `n = 0`. -/
theorem ChainComplex.next_nat (n : ℕ) : (ComplexShape.down ℕ).next n = n - 1 := by
  cases n with
  | zero => exact ChainComplex.next_nat_zero
  | succ k => exact ChainComplex.next_nat_succ k

/-- In the shape `ComplexShape.up' v`, the degree before `j` is `i` whenever `i + v = j`. -/
theorem ComplexShape.prev_up' {α : Type*} [Add α] [IsRightCancelAdd α] (v : α) {i j : α}
    (h : i + v = j) : (ComplexShape.up' v).prev j = i :=
  (ComplexShape.up' v).prev_eq' h

/-- In the shape `ComplexShape.up' v`, the degree after `i` is `j` whenever `i + v = j`. -/
theorem ComplexShape.next_up' {α : Type*} [Add α] [IsRightCancelAdd α] (v : α) {i j : α}
    (h : i + v = j) : (ComplexShape.up' v).next i = j :=
  (ComplexShape.up' v).next_eq' h
