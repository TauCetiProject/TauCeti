/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul

/-!
# Intertwining matrix powers

A rectangular matrix intertwining two square matrices also intertwines their powers.
-/

public section

namespace Matrix

/-- A rectangular intertwiner between two matrices intertwines their natural powers. -/
theorem pow_mul_eq_mul_pow_of_mul_eq_mul {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Semiring R]
    {A : Matrix m m R} {B : Matrix n n R} {X : Matrix m n R} (h : A * X = X * B) (k : ℕ) :
    A ^ k * X = X * B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

end Matrix
