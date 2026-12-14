/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Matrix.Diagonal

/-!
# Positive and negative parts of identity-matrix entries

Over a linearly ordered ring every entry of the identity matrix is nonnegative, so its positive
part is the entry itself and its negative part vanishes.
-/

public section

namespace Matrix

variable {n α : Type*} [DecidableEq n] [Ring α] [LinearOrder α] [IsOrderedRing α]

/-- Entrywise, the positive part of column `k` of the identity matrix is the standard basis
vector `e_k`. -/
@[simp]
theorem posPart_one_apply (i k : n) : ((1 : Matrix n n α) i k)⁺ = (Pi.single k 1 : n → α) i := by
  rw [posPart_eq_self.mpr (by rw [Matrix.one_apply]; split_ifs <;> simp), Matrix.one_apply,
    Pi.single_apply]

/-- The negative part of every entry of the identity matrix is zero. -/
@[simp]
theorem negPart_one_apply (i k : n) : ((1 : Matrix n n α) i k)⁻ = 0 :=
  negPart_eq_zero.mpr (by rw [Matrix.one_apply]; split_ifs <;> simp)

end Matrix
