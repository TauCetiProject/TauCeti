/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Star.SelfAdjoint

/-!
# The action `a • h = a h a⋆` on self-adjoint elements

A ring `A` with involution acts, as a multiplicative monoid, on its self-adjoint elements by
`a • h = a * h * star a`. The action is additive in `h`. For square matrices with the conjugate
transpose this is `h ↦ a h aᴴ` on the hermitian matrices, and the invertible matrices act through
`Units.instDistribMulAction`.

It is a definition and not an instance, because self-adjoint elements can carry other actions, such
as multiplication when `A` is commutative with trivial involution; use it with
`attribute [local instance]`.

## Main definitions

* `selfAdjoint.conjAction`: the action `a • h = a * h * star a` of `A` on `selfAdjoint A`.
-/

public section

namespace selfAdjoint

variable {A : Type*} [Ring A] [StarRing A]

/-- A ring with involution acts on its self-adjoint elements by `a • h = a * h * star a`. -/
abbrev conjAction : DistribMulAction A (selfAdjoint A) where
  smul a h := ⟨a * h * star a, h.property.conjugate a⟩
  one_smul h := Subtype.ext (by simp [HSMul.hSMul])
  mul_smul a b h := Subtype.ext (by simp [HSMul.hSMul, mul_assoc])
  smul_zero a := Subtype.ext (by simp [HSMul.hSMul])
  smul_add a h h' := Subtype.ext (by simp [HSMul.hSMul, mul_add, add_mul])

attribute [local instance] conjAction in
/-- `a` acts on the self-adjoint elements by `h ↦ a * h * star a`. -/
@[simp]
theorem coe_conjAction_smul (a : A) (h : selfAdjoint A) :
    ((a • h : selfAdjoint A) : A) = a * h * star a :=
  (rfl)

end selfAdjoint
