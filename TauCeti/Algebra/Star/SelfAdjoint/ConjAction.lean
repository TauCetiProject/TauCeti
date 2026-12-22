/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Star.SelfAdjoint

/-!
# Units acting on self-adjoint elements by `a • h = a h a⋆`

The units of a ring `A` with involution act additively on the self-adjoint elements of `A` by
`a • h = a * h * star a`. For square matrices with the conjugate transpose, this is the action
`h ↦ a h aᴴ` of a general linear group on the hermitian matrices.

It is a definition and not an instance, because units can act on self-adjoint elements in other
ways; use it with `attribute [local instance]`.

## Main definitions

* `selfAdjoint.unitsConjAction`: the action `a • h = a * h * star a` of `Aˣ` on `selfAdjoint A`.
-/

public section

namespace selfAdjoint

variable {A : Type*} [Ring A] [StarRing A]

/-- The units of a ring with involution act on its self-adjoint elements by
`a • h = a * h * star a`. -/
abbrev unitsConjAction : DistribMulAction Aˣ (selfAdjoint A) where
  smul a h := ⟨a * h * star (a : A), h.property.conjugate _⟩
  one_smul h := Subtype.ext (by simp [HSMul.hSMul])
  mul_smul a b h := Subtype.ext (by simp [HSMul.hSMul, mul_assoc])
  smul_zero a := Subtype.ext (by simp [HSMul.hSMul])
  smul_add a h h' := Subtype.ext (by simp [HSMul.hSMul, mul_add, add_mul])

attribute [local instance] unitsConjAction in
/-- A unit `a` acts on the self-adjoint elements by `h ↦ a * h * star a`. -/
@[simp]
theorem coe_unitsConjAction_smul (a : Aˣ) (h : selfAdjoint A) :
    ((a • h : selfAdjoint A) : A) = a * h * star (a : A) :=
  (rfl)

end selfAdjoint
