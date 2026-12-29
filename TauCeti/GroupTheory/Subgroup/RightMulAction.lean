/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Hom
public import Mathlib.Algebra.Group.Action.Opposite
public import Mathlib.Algebra.Group.Subgroup.MulOpposite
public import Mathlib.GroupTheory.Coset.Defs

/-!
# Right multiplication by a subgroup

`Subgroup.rightMulAction` restricts right multiplication to a subgroup. Activate it locally
to form balanced products or act on the fibres of the quotient map. The action is exposed
so that its scalar multiplication reduces to group multiplication in both constructions.
Install `Subgroup.rightMulAction_smulCommClass` and `MonoidHom.compHom_smulCommClass_op`
locally for the commuting translations on the two factors of a balanced product.
-/

public section

/-- Left multiplication through a homomorphism commutes with right multiplication. -/
theorem MonoidHom.compHom_smulCommClass_op {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) :
    letI := MulAction.compHom N f
    SMulCommClass M Nᵐᵒᵖ N :=
  SMul.comp.smulCommClass (⇑f)

namespace Subgroup

open MulOpposite

variable {G : Type*} [Group G] (K : Subgroup G)

/-- The right action `g · k = g k` of a subgroup `K` on the ambient group, written as an action of
`Kᵐᵒᵖ`. It is not a global instance. -/
@[expose, instance_reducible]
def rightMulAction : MulAction Kᵐᵒᵖ G :=
  MulAction.compHom G K.subtype.op

attribute [local instance] rightMulAction

/-- The right action of `k : K` on `G` is right multiplication by `k`. -/
@[simp]
theorem rightMulAction_op_smul (k : K) (g : G) : op k • g = g * k :=
  (rfl)

/-- Left multiplication commutes with the restricted right action. -/
theorem rightMulAction_smulCommClass : SMulCommClass G Kᵐᵒᵖ G :=
  SMul.comp.smulCommClass' (⇑K.subtype.op)

variable {K}

/-- Two elements of `G` have the same coset in `G ⧸ K` exactly when they are in one orbit of the
right action of `K`. -/
theorem quotientMk_eq_iff_exists_op_smul {g h : G} :
    (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk h ↔ ∃ k : K, op k • g = h := by
  simp only [rightMulAction_op_smul]
  rw [QuotientGroup.eq]
  exact ⟨fun hgh ↦ ⟨⟨_, hgh⟩, mul_inv_cancel_left g h⟩,
    fun ⟨k, hk⟩ ↦ by simp [← hk]⟩

/-- The right action of `K` on `G` is free. -/
theorem eq_one_of_op_smul_eq (g : G) (k : K) (h : op k • g = g) : k = 1 := by
  simpa using h

end Subgroup
