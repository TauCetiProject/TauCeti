/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Hom
public import Mathlib.Algebra.Group.Action.Opposite

/-!
# Actions by opposite scalars

For cancellative scalar multiplication by `αᵐᵒᵖ` the scalar is determined by its action at any
point (`TauCeti.op_smul_eq_op_smul_iff`). For a cancellative right monoid action, only the
identity can fix a point (`TauCeti.op_smul_eq_self_iff`).

For a right action of `M` on `X`, the scalar tower law determines the left scalar
multiplication by `M`. Both give the same result on every element of `X`, that is, the action is
central (`IsCentralScalar.of_isScalarTower`).
-/

public section

open MulOpposite

/-- Left multiplication through a homomorphism commutes with right multiplication. -/
theorem MonoidHom.compHom_smulCommClass_op {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) :
    letI := MulAction.compHom N f
    SMulCommClass M Nᵐᵒᵖ N :=
  SMul.comp.smulCommClass (⇑f)

/-- Under the scalar tower law, an element and its opposite act identically. -/
theorem TauCeti.IsScalarTower.op_smul_eq_smul {M X : Type*} [Monoid M] [SMul M X]
    [MulAction Mᵐᵒᵖ X] [IsScalarTower M Mᵐᵒᵖ X] (m : M) (x : X) :
    op m • x = m • x := by
  rw [← smul_one_smul Mᵐᵒᵖ m x, ← op_one, ← op_smul, smul_eq_mul, mul_one]

/-- Under the scalar tower law, the action of `M` on `X` is central: the left and right actions
agree. -/
theorem IsCentralScalar.of_isScalarTower (M X : Type*) [Monoid M] [SMul M X] [MulAction Mᵐᵒᵖ X]
    [IsScalarTower M Mᵐᵒᵖ X] : IsCentralScalar M X :=
  ⟨TauCeti.IsScalarTower.op_smul_eq_smul⟩

/-- For cancellative scalar multiplication by `αᵐᵒᵖ`, two scalars act identically at a point
if and only if they agree. -/
@[simp]
theorem TauCeti.op_smul_eq_op_smul_iff {α X : Type*} [SMul αᵐᵒᵖ X] [IsCancelSMul αᵐᵒᵖ X]
    {x : X} {g h : α} : op g • x = op h • x ↔ g = h :=
  ⟨fun hgh ↦ op_injective (IsCancelSMul.right_cancel _ _ x hgh), fun hgh ↦ hgh ▸ rfl⟩

/-- In a cancellative right monoid action, an element fixes a point exactly when it is `1`. -/
@[simp]
theorem TauCeti.op_smul_eq_self_iff {G X : Type*} [Monoid G] [MulAction Gᵐᵒᵖ X]
    [IsCancelSMul Gᵐᵒᵖ X] {x : X} {g : G} : op g • x = x ↔ g = 1 := by
  simpa only [op_one, one_smul] using TauCeti.op_smul_eq_op_smul_iff (x := x) (g := g) (h := 1)
