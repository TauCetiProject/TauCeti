/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Prod

/-!
# Conjugation on morphisms of a preadditive category

Precomposition and postcomposition commute by associativity. Pull back their
product action along the inverse source action and the target action.
-/

public section

open CategoryTheory

namespace Action

variable {C : Type*} [Category* C] [Preadditive C] {G : Type*} [Group G]

/-- Conjugation on morphisms. Use this action locally since the source and
target objects alone do not determine their actions. -/
@[instance_reducible]
def homDistribMulAction (A B : Action C G) : DistribMulAction G (A.V ⟶ B.V) :=
  letI : SMulCommClass (End A.V)ᵐᵒᵖ (End B.V) (A.V ⟶ B.V) :=
    ⟨fun a b f => (Category.assoc a.unop.asHom f b.asHom).symm⟩
  letI := DistribMulAction.prodOfSMulCommClass (End A.V)ᵐᵒᵖ (End B.V) (A.V ⟶ B.V)
  DistribMulAction.compHom _ (((MonoidHom.op A.ρ).comp (MulEquiv.inv' G).toMonoidHom).prod B.ρ)

/-- Conjugation precomposes with the inverse action and postcomposes with the action. -/
@[simp]
lemma homDistribMulAction_smul (A B : Action C G) (g : G) (f : A.V ⟶ B.V) :
    letI := A.homDistribMulAction B
    g • f = (A.ρ g⁻¹).asHom ≫ f ≫ (B.ρ g).asHom := (rfl)

end Action
