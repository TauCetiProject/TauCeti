/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Invertible basis changes on rectangular matrices

Changing bases at both ends of a rectangular matrix preserves whether it has a left inverse.
This works over a semiring, without identifying left-invertibility with injectivity.
-/

public section

namespace Matrix

/-- A rectangular matrix has a left inverse in the changed bases exactly when it has one in
its original bases. -/
theorem exists_mul_eq_one_units_mul_units_iff {R m n : Type*} [Semiring R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (M : Matrix m n R)
    (u : GL m R) (v : GL n R) :
    (∃ L : Matrix n m R, L * (u.val * M * v.val) = 1) ↔ ∃ L : Matrix n m R, L * M = 1 := by
  constructor
  · rintro ⟨L, hL⟩
    have h := congrArg (fun A : Matrix n n R ↦ v.val * A * v⁻¹.val) hL
    refine ⟨v.val * L * u.val, ?_⟩
    simpa [Matrix.mul_assoc, ← Matrix.mul_assoc M] using h
  · rintro ⟨L, hL⟩
    refine ⟨v⁻¹.val * L * u⁻¹.val, ?_⟩
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc u⁻¹.val, ← Matrix.mul_assoc L, hL]

end Matrix
