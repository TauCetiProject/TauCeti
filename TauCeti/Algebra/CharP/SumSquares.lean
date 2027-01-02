/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Basic
import Mathlib.NumberTheory.SumFourSquares

/-!
# Sums of two squares in prime characteristic

Casting the identity from `Int.exists_sq_add_sq_add_one_eq_mul` gives a point on the
conic `x² + y² + 1 = 0` in every semiring of prime characteristic.
-/

public section

/-- A semiring of prime characteristic, in particular every finite field, has a solution of
`x² + y² + 1 = 0`. -/
theorem CharP.exists_sq_add_sq_add_one_eq_zero (R : Type*) [Semiring R] (p : ℕ)
    [Fact p.Prime] [CharP R p] : ∃ x y : R, x ^ 2 + y ^ 2 + 1 = 0 := by
  obtain ⟨a, b, k, -, -, h⟩ := Int.exists_sq_add_sq_add_one_eq_mul p
  exact ⟨a, b, by simpa using congrArg (Nat.cast : ℕ → R) h⟩
