/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul

/-!
# Matrices with at most one row or column

An invertible matrix over a semiring whose index type has at most one element has a unit as its
entry, and the entry of the inverse matrix is the inverse of that unit. More generally, any two
matrices indexed by a subsingleton type over a commutative multiplication commute.

## Main results

* `Units.val_mul_inv_apply_of_subsingleton`: the product of the two entries is `1`.
* `Matrix.commute_of_subsingleton`: any two matrices indexed by a subsingleton type over an
  additive commutative monoid with commutative multiplication commute.
-/

public section

namespace Units

variable {n R : Type*} [Fintype n] [DecidableEq n] [Subsingleton n] [Semiring R]

/-- If the index type has at most one element, an entry of an invertible matrix times the entry of
its inverse is `1`. -/
theorem val_mul_inv_apply_of_subsingleton (U : (Matrix n n R)ˣ) (i : n) :
    U.val i i * U.inv i i = 1 := by
  have h := congrFun (congrFun U.val_inv i) i
  rwa [Matrix.mul_apply, Fintype.sum_subsingleton _ i, Matrix.one_apply_eq] at h

end Units

/-- Any two matrices indexed by a subsingleton type over an additive commutative monoid with
commutative multiplication commute. -/
theorem Matrix.commute_of_subsingleton {m R : Type*} [Fintype m] [Subsingleton m]
    [AddCommMonoid R] [CommMagma R] (a b : Matrix m m R) : Commute a b := by
  ext i j
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Subsingleton.elim i k, Subsingleton.elim j k, mul_comm]
