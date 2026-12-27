/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Opposite

/-!
# Compatible actions of a monoid and its opposite

For a right action of `M` on `X`, the scalar tower law determines the left scalar
multiplication by `M`. Both give the same result on every element of `X`, that is, the action is
central (`IsCentralScalar.of_isScalarTower`).
-/

public section

open MulOpposite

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
