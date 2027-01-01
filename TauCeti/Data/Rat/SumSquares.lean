/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Algebra.Order.Star.Rat

/-! # Sums of squares in the rational numbers -/

public section

/-- A rational number is a sum of squares exactly when it is nonnegative. -/
@[simp] theorem Rat.isSumSq_iff_nonneg {x : ℚ} : IsSumSq x ↔ 0 ≤ x := by
  have h : {y : ℚ | IsSquare y} = Set.range fun y ↦ y * y := by
    ext y
    simp only [IsSquare, Set.mem_ofPred_eq, Set.mem_range, eq_comm]
  rw [← AddSubmonoid.mem_sumSq, ← AddSubmonoid.closure_isSquare, h,
    Rat.addSubmonoid_closure_range_mul_self, AddSubmonoid.mem_nonneg]
