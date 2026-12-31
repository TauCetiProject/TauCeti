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
`Preadditive.homWhisker` precomposes and postcomposes by arbitrary morphisms.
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

end Action

namespace CategoryTheory.Preadditive

variable {C : Type*} [Category* C] [Preadditive C] {X X' Y Y' : C}

/-- Precompose by `i` and postcompose by `j` on the additive group of morphisms. -/
noncomputable def homWhisker (i : X' ⟶ X) (j : Y ⟶ Y') : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y') :=
  ((leftComp _ i).comp (rightComp _ j)).toIntLinearMap

/-- Evaluate precomposition and postcomposition on a morphism. -/
@[simp]
lemma homWhisker_apply (i : X' ⟶ X) (j : Y ⟶ Y') (f : X ⟶ Y) :
    homWhisker i j f = i ≫ f ≫ j := (rfl)

/-- Two successive whiskerings compose the left and right morphisms in opposite orders. -/
theorem homWhisker_comp {U Z : C} (i : U ⟶ X') (j : X' ⟶ X) (k : Y ⟶ Y') (l : Y' ⟶ Z) :
    (homWhisker i l).comp (homWhisker j k) = homWhisker (i ≫ j) (k ≫ l) := by
  ext f
  simp only [LinearMap.comp_apply, homWhisker_apply, Category.assoc]

/-- Evaluate the composition law on a morphism between the middle objects. -/
theorem homWhisker_comp_apply {U Z : C} (i : U ⟶ X') (j : X' ⟶ X) (f : X ⟶ Y)
    (k : Y ⟶ Y') (l : Y' ⟶ Z) :
    i ≫ (j ≫ f ≫ k) ≫ l = (i ≫ j) ≫ f ≫ (k ≫ l) := by
  simpa only [LinearMap.comp_apply, homWhisker_apply] using
    LinearMap.congr_fun (homWhisker_comp i j k l) f

end CategoryTheory.Preadditive

namespace Action

open CategoryTheory.Preadditive

variable {C : Type*} [Category* C] [Preadditive C]

/-- Whiskering intertwines the conjugation actions after restriction along `q`. -/
lemma homWhisker_smul {G H : Type*} [DivisionMonoid G] [Group H]
    (A B : Action C G) (A' B' : Action C H) (q : H →* G)
    (i : A' ⟶ (res _ q).obj A) (j : (res _ q).obj B ⟶ B') (g : H) (f : A.V ⟶ B.V) :
    homWhisker i.hom j.hom ((A.ρ (q g)⁻¹).asHom ≫ f ≫ (B.ρ (q g)).asHom) =
      (A'.ρ g⁻¹).asHom ≫ homWhisker i.hom j.hom f ≫ (B'.ρ g).asHom := by
  -- Restriction preserves the underlying object, so the two carriers agree after unfolding res.
  erw [homWhisker_apply, homWhisker_apply]
  exact CommSq.whisker_w ⟨i.comm_inv_res g⟩ ⟨j.comm g⟩ f

end Action
