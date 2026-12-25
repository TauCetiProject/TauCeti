/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# An invertible matrix times a nonzero rectangular matrix

For `u : GL n R` and a nonzero rectangular matrix `Q : Matrix n m R`, `u * Q ≠ 0`
(`Matrix.GeneralLinearGroup.val_mul_ne_zero`). The usual `Units.mul_right_eq_zero` needs `Q`
to be square.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n m R : Type*} [Fintype n] [DecidableEq n] [Semiring R]

/-- An invertible matrix times a nonzero rectangular matrix is nonzero. -/
theorem val_mul_ne_zero (u : GL n R) {Q : Matrix n m R} (hQ : Q ≠ 0) :
    (u : Matrix n n R) * Q ≠ 0 := fun h ↦
  hQ <| Matrix.mul_right_injective_of_inv _ _ u.inv_mul (h.trans (Matrix.mul_zero _).symm)

end Matrix.GeneralLinearGroup
