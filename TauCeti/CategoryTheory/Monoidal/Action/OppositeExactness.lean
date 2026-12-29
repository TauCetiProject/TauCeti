/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Projective
public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.End
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Exactness of opposite module categories

For a rigid monoidal category acting on an abelian category, exactness is unchanged after taking
the ordinary opposite of both the actor and the module category. We also construct the right
action on the opposite module category given by

```text
op m ⊙ᵣ X = op (Xᵁ ⊙ₗ m)
```

and show that its native exactness condition is equivalent to exactness of the original action.

The rigid structure on the ordinary opposite category is kept as named data. It is installed only
locally in proofs, avoiding a competing global choice of duals.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 7.5.1
  and Remark 7.8.6(i)
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite Opposite
open scoped MonoidalLeftAction MonoidalRightAction

universe v₁ v₂ u₁ u₂

namespace TauCeti

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Abelian M] [MonoidalLeftAction C M]

section OrdinaryOpposite

variable [RigidCategory C]

/-- An exact pairing in `C` gives an exact pairing in the ordinary opposite category, with the
two objects interchanged. -/
@[instance_reducible]
def ordinaryOppositeExactPairing {X Y : C} [ExactPairing X Y] :
    ExactPairing (op Y) (op X) where
  coevaluation' := (ε_ X Y).op
  evaluation' := (η_ X Y).op
  coevaluation_evaluation' := by
    apply Quiver.Hom.unop_inj
    change ((η_ X Y ▷ X) ≫ (α_ X Y X).hom) ≫ (X ◁ ε_ X Y) =
      (λ_ X).hom ≫ (ρ_ X).inv
    simpa only [Category.assoc] using ExactPairing.evaluation_coevaluation X Y
  evaluation_coevaluation' := by
    apply Quiver.Hom.unop_inj
    change ((Y ◁ η_ X Y) ≫ (α_ Y X Y).inv) ≫ (ε_ X Y ▷ Y) =
      (ρ_ Y).hom ≫ (λ_ Y).inv
    simpa only [Category.assoc] using ExactPairing.coevaluation_evaluation X Y

/-- The named right-dual choice on the ordinary opposite of a rigid monoidal category. -/
@[instance_reducible]
def ordinaryOppositeHasRightDual (X : Cᵒᵖ) : HasRightDual X where
  rightDual := op (ᘁ X.unop : C)
  exact := ordinaryOppositeExactPairing

/-- The named left-dual choice on the ordinary opposite of a rigid monoidal category. -/
@[instance_reducible]
def ordinaryOppositeHasLeftDual (X : Cᵒᵖ) : HasLeftDual X where
  leftDual := op (X.unopᘁ : C)
  exact := ordinaryOppositeExactPairing

/-- A named rigid structure on the ordinary opposite category. This is deliberately not a global
instance, since its chosen duals would compete with other opposite-category constructions. -/
@[instance_reducible]
def ordinaryOppositeRigidCategory : RigidCategory Cᵒᵖ where
  toRightRigidCategory := RightRigidCategory.mk (rightDual := ordinaryOppositeHasRightDual)
  toLeftRigidCategory := LeftRigidCategory.mk (leftDual := ordinaryOppositeHasLeftDual)

/-- Exactness passes from a left module category to the ordinary opposite action. -/
theorem isExactModule_opposite [IsExactModule C M] :
    letI := MonoidalLeftAction.oppositeLeftAction (C := C) (D := M)
    IsExactModule Cᵒᵖ Mᵒᵖ := by
  let := MonoidalLeftAction.oppositeLeftAction (C := C) (D := M)
  constructor
  intro P hP m
  have hI : Injective P.unop := Injective.injective_iff_projective_op.mpr (by simpa using hP)
  let := hI
  change Projective (op (P.unop ⊙ₗ m.unop))
  exact Injective.injective_iff_projective_op.mp
    (IsExactModule.injective_actionObj P.unop m.unop)

/-- If the ordinary opposite action is exact, then the original action is exact. The proof uses
the named rigid structure on `Cᵒᵖ` only locally. -/
theorem isExactModule_of_opposite
    (h : letI := MonoidalLeftAction.oppositeLeftAction (C := C) (D := M)
      IsExactModule Cᵒᵖ Mᵒᵖ) : IsExactModule C M := by
  let := MonoidalLeftAction.oppositeLeftAction (C := C) (D := M)
  let := h
  let := ordinaryOppositeRigidCategory (C := C)
  constructor
  intro P hP m
  have : Injective (op P) := Injective.projective_iff_injective_op.mp hP
  have hinj := IsExactModule.injective_actionObj (op P) (op m)
  change Injective (op (P ⊙ₗ m)) at hinj
  exact Injective.projective_iff_injective_op.mpr hinj

/-- Exactness of a rigid left module category is equivalent to exactness of its ordinary
opposite left action. -/
theorem isExactModule_iff_opposite :
    IsExactModule C M ↔
      letI := MonoidalLeftAction.oppositeLeftAction (C := C) (D := M)
      IsExactModule Cᵒᵖ Mᵒᵖ :=
  ⟨fun _ ↦ isExactModule_opposite, isExactModule_of_opposite⟩

end OrdinaryOpposite

section DualOppositeRightAction

variable [RigidCategory C]

/-- The right action of `C` on `Mᵒᵖ` obtained by applying the chosen right dual and then the
ordinary opposite action. On objects it is `op m ⊙ᵣ X = op (Xᘁ ⊙ₗ m)`. -/
@[expose, instance_reducible]
noncomputable def dualOppositeRightAction : MonoidalRightAction C Mᵒᵖ :=
  letI := MonoidalLeftAction.oppositeLeftAction (C := C) (D := M)
  letI := MonoidalRightAction.monoidalOppositeRightAction (C := Cᵒᵖ) (D := Mᵒᵖ)
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (rightDualFunctor C ⋙ MonoidalRightAction.curriedAction (Cᵒᵖ)ᴹᵒᵖ Mᵒᵖ)

omit [Abelian M] in
/-- Object formula for the dual opposite right action. -/
@[simp]
theorem dualOppositeRightAction_obj (X : C) (m : Mᵒᵖ) :
    letI := dualOppositeRightAction (C := C) (M := M)
    m ⊙ᵣ X = op ((Xᘁ : C) ⊙ₗ m.unop) :=
  rfl

omit [Abelian M] in
/-- An actor morphism acts on the dual opposite module by the opposite of its right mate acting
on the original module. -/
@[simp]
theorem dualOppositeRightAction_actionHomRight {X Y : C} (f : X ⟶ Y) (m : Mᵒᵖ) :
    letI := dualOppositeRightAction (C := C) (M := M)
    m ⊴ᵣ f = (fᘁ ⊵ₗ m.unop).op :=
  rfl

/-- The native exactness predicate for a right action, expressed through its corresponding left
action by the monoidal opposite. -/
@[expose]
def IsExactRightModule (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (M : Type u₂) [Category.{v₂} M] [MonoidalRightAction C M] : Prop :=
  letI := MonoidalLeftAction.monoidalOppositeLeftAction C M
  IsExactModule Cᴹᵒᵖ M

/-- Exactness of the original action implies native exactness of the dual opposite right action. -/
theorem isExactRightModule_dualOpposite [IsExactModule C M] :
    letI := dualOppositeRightAction (C := C) (M := M)
    IsExactRightModule C Mᵒᵖ := by
  let := dualOppositeRightAction (C := C) (M := M)
  let := MonoidalLeftAction.monoidalOppositeLeftAction C Mᵒᵖ
  constructor
  intro P hP m
  change Projective (op (((P.unmop)ᘁ : C) ⊙ₗ m.unop))
  have hP' : Projective P.unmop :=
    ((MonoidalOpposite.unmopEquiv C).map_projective_iff P).2 hP
  let := hP'
  have : Injective ((P.unmop)ᘁ : C) := (injective_rightDual_iff P.unmop).2 inferInstance
  exact Injective.injective_iff_projective_op.mp
    (IsExactModule.injective_actionObj ((P.unmop)ᘁ : C) m.unop)

/-- Native exactness of the dual opposite right action implies exactness of the original action.
The comparison used in the reverse direction is the mixed dual isomorphism `(ᘁI)ᘁ ≅ I`. -/
theorem isExactModule_of_dualOppositeRight
    (h : letI := dualOppositeRightAction (C := C) (M := M)
      IsExactRightModule C Mᵒᵖ) : IsExactModule C M := by
  apply isExactModule_of_opposite
  let := MonoidalLeftAction.oppositeLeftAction (C := C) (D := M)
  constructor
  intro J hJ m
  have : Injective J.unop := Injective.injective_iff_projective_op.mpr (by simpa using hJ)
  have : Projective (ᘁ J.unop : C) := (projective_leftDual_iff J.unop).2 inferInstance
  have hPmop : Projective (mop (ᘁ J.unop : C)) :=
    ((MonoidalOpposite.mopEquiv C).map_projective_iff (ᘁ J.unop : C)).2 inferInstance
  let := hPmop
  let := dualOppositeRightAction (C := C) (M := M)
  let := MonoidalLeftAction.monoidalOppositeLeftAction C Mᵒᵖ
  change IsExactModule Cᴹᵒᵖ Mᵒᵖ at h
  have hP := h.projective_actionObj (mop (ᘁ J.unop : C)) m
  change Projective (m ⊙ᵣ (ᘁ J.unop : C)) at hP
  rw [dualOppositeRightAction_obj] at hP
  change Projective (op (J.unop ⊙ₗ m.unop))
  let native : HasRightDual (ᘁ J.unop : C) := RightRigidCategory.rightDual _
  let i : native.rightDual ≅ J.unop :=
    rightDualIso (@HasRightDual.exact C _ _ _ native) HasLeftDual.exact
  let actionIso : (native.rightDual ⊙ₗ m.unop) ≅ (J.unop ⊙ₗ m.unop) :=
    { hom := i.hom ⊵ₗ m.unop
      inv := i.inv ⊵ₗ m.unop
      hom_inv_id := MonoidalLeftAction.hom_inv_actionHomLeft i m.unop
      inv_hom_id := MonoidalLeftAction.inv_hom_actionHomLeft i m.unop }
  exact Projective.of_iso actionIso.op.symm hP

/-- Exactness of a rigid left module category is equivalent to native exactness of its dual
opposite right action. -/
theorem isExactModule_iff_dualOppositeRight :
    IsExactModule C M ↔
      letI := dualOppositeRightAction (C := C) (M := M)
      IsExactRightModule C Mᵒᵖ :=
  ⟨fun _ ↦ isExactRightModule_dualOpposite, isExactModule_of_dualOppositeRight⟩

end DualOppositeRightAction

end TauCeti
