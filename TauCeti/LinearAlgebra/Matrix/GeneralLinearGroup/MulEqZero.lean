/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Invertible matrices are left cancellable against rectangular matrices

For `u : GL n R` and a rectangular matrix `Q : Matrix n m R`, `u * Q = 0` exactly when `Q = 0`
(`Matrix.GeneralLinearGroup.val_mul_eq_zero_iff`). The usual `Units.mul_right_eq_zero` needs `Q`
to be square.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n m R : Type*} [Fintype n] [DecidableEq n] [Semiring R]

/-- An invertible matrix times a rectangular matrix is zero exactly when the latter is. -/
@[simp]
theorem val_mul_eq_zero_iff (u : GL n R) {Q : Matrix n m R} :
    (u : Matrix n n R) * Q = 0 ↔ Q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mul_zero]⟩
  rw [← Matrix.one_mul Q, ← u.inv_mul, Matrix.mul_assoc, h, Matrix.mul_zero]

/-- An invertible matrix times a nonzero rectangular matrix is nonzero. -/
theorem val_mul_ne_zero (u : GL n R) {Q : Matrix n m R} (hQ : Q ≠ 0) :
    (u : Matrix n n R) * Q ≠ 0 :=
  (val_mul_eq_zero_iff u).not.2 hQ

end Matrix.GeneralLinearGroup
