/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Neighbouring degrees of the chain complex shape on `ℕ`

Mathlib computes the degree below `n` in the shape `ComplexShape.down ℕ` separately for `n = 0`
(`ChainComplex.next_nat_zero`) and for a successor (`ChainComplex.next_nat_succ`). Since
subtraction on `ℕ` is truncated, both cases are the single formula `n - 1`
(`ChainComplex.next_nat`), which lets statements about a degree `n` of a chain complex name its
neighbour without splitting on `n`.
-/

public section

/-- The degree below `n` in a chain complex indexed by `ℕ` is `n - 1`, also for `n = 0`. -/
theorem ChainComplex.next_nat (n : ℕ) : (ComplexShape.down ℕ).next n = n - 1 := by
  cases n with
  | zero => exact ChainComplex.next_nat_zero
  | succ k => exact ChainComplex.next_nat_succ k

namespace TauCeti

/-- In the opposite of the chain complex shape on `ℕ`, the degree after `n` is `n + 1`. -/
@[simp]
theorem down_symm_next (n : ℕ) : (ComplexShape.down ℕ).symm.next n = n + 1 :=
  ComplexShape.next_eq' (c := (ComplexShape.down ℕ).symm) (i := n) (j := n + 1) rfl

/-- In the opposite of the chain complex shape on `ℕ`, the degree before `n + 1` is `n`. -/
@[simp]
theorem down_symm_prev_succ (n : ℕ) : (ComplexShape.down ℕ).symm.prev (n + 1) = n :=
  ComplexShape.prev_eq' (c := (ComplexShape.down ℕ).symm) (i := n + 1) (j := n) rfl

end TauCeti
