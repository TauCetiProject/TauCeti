/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Invertible.Defs

/-!
# Inverses of elements equal to one, and of scalar multiples

Mathlib's `invOf_one` computes `⅟1` for an element that is syntactically `1`. This file records
the same value for an element that is only provably equal to `1`, whatever its `Invertible`
witness, so that it can be used when the element is a compound term that cannot be substituted.
It also makes a scalar multiple `c • a` of an invertible element by an invertible scalar
invertible, with inverse `⅟c • ⅟a`, as an instance.

## Main results

* `TauCeti.invOf_eq_one_of_eq_one`: if `a = 1`, then `⅟a = 1`.
* `TauCeti.invertibleSMul`: `c • a` is invertible when `c` and `a` are.
* `TauCeti.invOf_smul`: `⅟(c • a) = ⅟c • ⅟a`.
-/

public section

namespace TauCeti

/-- An element equal to `1` has inverse `1`, whatever its `Invertible` witness. -/
theorem invOf_eq_one_of_eq_one {M : Type*} [Monoid M] {a : M} [Invertible a] (h : a = 1) :
    ⅟a = 1 :=
  invOf_eq_right_inv (by rw [h, mul_one])

/-- A scalar multiple `c • a` of an invertible element `a` by an invertible scalar `c` is
invertible, with inverse `⅟c • ⅟a`. -/
instance invertibleSMul {α M : Type*} [Monoid α] [Monoid M] [MulAction α M]
    [IsScalarTower α M M] [SMulCommClass α M M] (c : α) (a : M) [Invertible c] [Invertible a] :
    Invertible (c • a) where
  invOf := ⅟c • ⅟a
  invOf_mul_self := by rw [smul_mul_smul_comm, invOf_mul_self, invOf_mul_self, one_smul]
  mul_invOf_self := by rw [smul_mul_smul_comm, mul_invOf_self, mul_invOf_self, one_smul]

/-- The inverse of a scalar multiple is the scalar multiple of the inverses. -/
theorem invOf_smul {α M : Type*} [Monoid α] [Monoid M] [MulAction α M] [IsScalarTower α M M]
    [SMulCommClass α M M] (c : α) (a : M) [Invertible c] [Invertible a] [Invertible (c • a)] :
    ⅟(c • a) = ⅟c • ⅟a :=
  invOf_eq_right_inv (by rw [smul_mul_smul_comm, mul_invOf_self, mul_invOf_self, one_smul])

end TauCeti
