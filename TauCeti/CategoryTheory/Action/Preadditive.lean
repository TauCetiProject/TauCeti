/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Prod
import TauCeti.CategoryTheory.Action.Restriction
import TauCeti.CategoryTheory.CommSq

/-!
# Conjugation on morphisms of a preadditive category

Precomposition and postcomposition commute by associativity. Pull back their
product action along the inverse source action and the target action.
`Action.homWhisker` precomposes and postcomposes by equivariant maps after restriction.
`Action.homWhisker_smul` proves compatibility with conjugation.
-/

public section

open CategoryTheory

namespace Action

variable {C : Type*} [Category* C] [Preadditive C]

section Conjugation

variable {G : Type*} [Group G]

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

end Conjugation

section Whisker

variable {G H : Type*} [Monoid G] [Monoid H]
  (A B : Action C G) (A' B' : Action C H)

/-- Precompose and postcompose by equivariant maps after restriction along `q`. -/
-- Expose the linear map so that maps built from it evaluate definitionally on morphisms.
@[expose]
noncomputable def homWhisker (q : H →* G)
    (i : A' ⟶ (res _ q).obj A) (j : (res _ q).obj B ⟶ B') :
    (A.V ⟶ B.V) →ₗ[ℤ] (A'.V ⟶ B'.V) :=
  ((Preadditive.leftComp _ i.hom).comp (Preadditive.rightComp _ j.hom)).toIntLinearMap

/-- Evaluate the linear map on an underlying morphism. -/
@[simp]
lemma homWhisker_apply (q : H →* G)
    (i : A' ⟶ (res _ q).obj A) (j : (res _ q).obj B ⟶ B') (f : A.V ⟶ B.V) :
    A.homWhisker B A' B' q i j f = i.hom ≫ f ≫ j.hom := (rfl)

end Whisker

/-- Whiskering intertwines the conjugation actions after restriction along `q`. -/
lemma homWhisker_smul {G H : Type*} [DivisionMonoid G] [Group H]
    (A B : Action C G) (A' B' : Action C H) (q : H →* G)
    (i : A' ⟶ (res _ q).obj A) (j : (res _ q).obj B ⟶ B') (g : H) (f : A.V ⟶ B.V) :
    A.homWhisker B A' B' q i j ((A.ρ (q g)⁻¹).asHom ≫ f ≫ (B.ρ (q g)).asHom) =
      (A'.ρ g⁻¹).asHom ≫ A.homWhisker B A' B' q i j f ≫ (B'.ρ g).asHom := by
  rw [homWhisker_apply, homWhisker_apply]
  exact CommSq.whisker_w ⟨i.comm_inv_res g⟩ ⟨j.comm g⟩ f

end Action
