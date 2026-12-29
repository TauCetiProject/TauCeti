/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.InvolutionTwist
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.Tactic.Module
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import TauCeti.CategoryTheory.Bicategory.Adjunction.Triangle
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

/-!
# Duals in a monoidal category with twisted associator

Let `w` be a twist of the associator of a monoidal category `C` (`TauCeti.AssociatorTwist`). An
exact pairing `η : 𝟙 ⟶ X ⊗ Y`, `ε : Y ⊗ X ⟶ 𝟙` of `C` need not be one of the twisted category,
since the associator occurs in the triangle identities. If the triangle identity on `X` holds in
the twisted category for `η` and some `ε' : Y ⊗ X ⟶ 𝟙`, then so does the one on `Y`, and `η` and
`ε'` are an exact pairing of the twisted category
(`TauCeti.AssociatorTwist.exactPairingOfEvaluation`), by
`CategoryTheory.Bicategory.right_triangle_of_left_triangle_of_injective_unit`. This file corrects
the evaluation in two cases, for a linear category `C`.

* The twist is multiplication by a unit `u` on `X ⊗ Y ⊗ X`. Then `η` and `u⁻¹ • ε` are an exact
  pairing of the twisted category (`TauCeti.AssociatorTwist.exactPairingOfSmul`).
* The twist is that by a monoidal involution `z` of the identity functor, for `2` invertible. Then
  `η` and `ε`, multiplied by `-1` on the tensor product of the odd parts of `Y` and `X`, are an
  exact pairing (`TauCeti.AssociatorTwist.ofInvolutionExactPairing`). So the twist of a rigid
  category by an involution is rigid.

## Main declarations

* `TauCeti.AssociatorTwist.exactPairingOfEvaluation`: the pairing given by a corrected evaluation.
* `TauCeti.AssociatorTwist.exactPairingOfSmul`: the pairing for a scalar twist.
* `TauCeti.AssociatorTwist.ofInvolutionExactPairing`: the pairing for the twist by an involution.
* `TauCeti.AssociatorTwist.ofInvolutionHasRightDual`,
  `TauCeti.AssociatorTwist.ofInvolutionHasLeftDual`: the duals of one object in that twist.
* `TauCeti.AssociatorTwist.ofInvolutionRigidCategory`: the twist of a rigid category by an
  involution is rigid.
* `TauCeti.AssociatorTwist.ofInvolutionRightRigidCategory_evaluation`,
  `TauCeti.AssociatorTwist.ofInvolutionLeftRigidCategory_evaluation`: the evaluations of the rigid
  structure.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §2.10, for duals in
  a monoidal category.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

universe v u w

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace AssociatorTwist

section Evaluation

variable (w : AssociatorTwist C) (X Y : C) [ExactPairing X Y] (ε' : Y ⊗ X ⟶ 𝟙_ C)
  (h : η_ X Y ▷ X ≫ ((α_ X Y X).hom ≫ (w.app X Y X).hom) ≫ X ◁ ε' = (λ_ X).hom ≫ (ρ_ X).inv)

include h in
private theorem evaluation_triangle :
    Y ◁ η_ X Y ≫ ((w.app Y X Y).inv ≫ (α_ Y X Y).inv) ≫ ε' ▷ Y = (ρ_ Y).hom ≫ (λ_ Y).inv := by
  -- The twisted category as a bicategory with one object. Its data are those of `C`, with the
  -- associator of `associator_hom`.
  let b := MonoidalSingleObj.star w.Twisted
  have t := Bicategory.right_triangle_of_left_triangle_of_injective_unit (a := b) (b := b)
    (f := w.toTwisted.obj X) (g := w.toTwisted.obj Y) (by exact η_ X Y) (by exact ε')
    ((Bicategory.leftZigzag_eq _ _).trans (by exact h))
    (fun _ _ e ↦ ExactPairing.rightDualHom_ext (C := C) (X := X) (Y := Y) e)
  exact (Bicategory.rightZigzag_eq _ _).symm.trans t

/-- **An exact pairing in the twisted category from a corrected evaluation.** Let `X` and `Y` be an
exact pairing in `C` and `ε' : Y ⊗ X ⟶ 𝟙` a morphism that satisfies, with the coevaluation of `C`
and the twisted associator, the triangle identity on `X`. Then the coevaluation of `C` and `ε'` are
an exact pairing of the twisted category: the triangle identity on `Y` is a consequence. -/
@[implicit_reducible]
def exactPairingOfEvaluation : ExactPairing (w.toTwisted.obj X) (w.toTwisted.obj Y) where
  coevaluation' := η_ X Y
  evaluation' := ε'
  coevaluation_evaluation' := by exact w.evaluation_triangle X Y ε' h
  evaluation_coevaluation' := by exact h

/-- The coevaluation of `exactPairingOfEvaluation` is that of `C`. -/
@[simp]
theorem exactPairingOfEvaluation_coevaluation :
    letI := exactPairingOfEvaluation w X Y ε' h
    η_ (w.toTwisted.obj X) (w.toTwisted.obj Y) = η_ X Y := (rfl)

/-- The evaluation of `exactPairingOfEvaluation` is the given one. -/
@[simp]
theorem exactPairingOfEvaluation_evaluation :
    letI := exactPairingOfEvaluation w X Y ε' h
    ε_ (w.toTwisted.obj X) (w.toTwisted.obj Y) = ε' := (rfl)

end Evaluation

variable [Preadditive C]

section Scalar

variable {R : Type w} [Semiring R] [Linear R C] (w : AssociatorTwist C) (X Y : C)

section Composites

variable [ExactPairing X Y]

/-- If the twist is multiplication by `u` on `X ⊗ Y ⊗ X`, then so is the composite of the first
triangle identity in the twisted category. -/
theorem coevaluation_whiskerRight_comp_whiskerLeft_evaluation_of_app_hom {u : R}
    (h : (w.app X Y X).hom = u • 𝟙 _) :
    η_ X Y ▷ X ≫ ((α_ X Y X).hom ≫ (w.app X Y X).hom) ≫ X ◁ ε_ X Y =
      u • ((λ_ X).hom ≫ (ρ_ X).inv) := by
  simp [h]

/-- If the inverse of the twist is multiplication by `u` on `Y ⊗ X ⊗ Y`, then so is the composite of
the second triangle identity in the twisted category. -/
theorem whiskerLeft_coevaluation_comp_evaluation_whiskerRight_of_app_inv {u : R}
    (h : (w.app Y X Y).inv = u • 𝟙 _) :
    Y ◁ η_ X Y ≫ ((w.app Y X Y).inv ≫ (α_ Y X Y).inv) ≫ ε_ X Y ▷ Y =
      u • ((ρ_ Y).hom ≫ (λ_ Y).inv) := by
  simp [h]

end Composites

variable [MonoidalPreadditive C] [MonoidalLinear R C] [ExactPairing X Y] {u : Rˣ}
  (h : (w.app X Y X).hom = (u : R) • 𝟙 _)

include h in
private theorem scalar_triangle :
    η_ X Y ▷ X ≫ ((α_ X Y X).hom ≫ (w.app X Y X).hom) ≫ X ◁ ((↑u⁻¹ : R) • ε_ X Y) =
      (λ_ X).hom ≫ (ρ_ X).inv := by
  simp [h, smul_smul]

/-- **An exact pairing in the twisted category, for a scalar twist.** If the twist is multiplication
by a unit `u` on `X ⊗ Y ⊗ X`, then the coevaluation of an exact pairing of `C` and `u⁻¹` times its
evaluation are an exact pairing of the twisted category. Nothing is assumed on `Y ⊗ X ⊗ Y`. -/
@[implicit_reducible]
def exactPairingOfSmul : ExactPairing (w.toTwisted.obj X) (w.toTwisted.obj Y) :=
  w.exactPairingOfEvaluation X Y ((↑u⁻¹ : R) • ε_ X Y) (by exact w.scalar_triangle X Y h)

-- The formulas for the special pairings have a high priority. The formulas for
-- `exactPairingOfEvaluation` apply to them too, but only where their definitions are visible.
/-- The coevaluation of `exactPairingOfSmul` is that of `C`. -/
@[simp high]
theorem exactPairingOfSmul_coevaluation :
    letI := exactPairingOfSmul w X Y h
    η_ (w.toTwisted.obj X) (w.toTwisted.obj Y) = η_ X Y := (rfl)

/-- The evaluation of `exactPairingOfSmul` is `u⁻¹` times that of `C`. -/
@[simp high]
theorem exactPairingOfSmul_evaluation :
    letI := exactPairingOfSmul w X Y h
    ε_ (w.toTwisted.obj X) (w.toTwisted.obj Y) = (↑u⁻¹ : R) • ε_ X Y := (rfl)

end Scalar

section Involution

variable (R : Type w) [CommRing R] [Linear R C] [Invertible (2 : R)] [MonoidalPreadditive C]
  [MonoidalLinear R C]
variable {z : 𝟭 C ⟶ 𝟭 C} [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) (X Y : C) [ExactPairing X Y]

include hz

/-- After the coevaluation, the twist on `X ⊗ Y ⊗ X` is the sign on the odd parts of `Y` and the
second `X`. -/
private theorem coevaluation_whiskerRight_comp_ofInvolution_app :
    η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ ((ofInvolution R z hz).app X Y X).hom =
      η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ NatTrans.oddScale z (-1 : R) Y X := by
  have h : η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z X) =
      η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ (oddPart R z Y ⊗ₘ oddPart R z X) := by
    rw [← id_tensorHom, ← associator_naturality, ← associator_naturality, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      comp_id_tensorHom_oddPart R hz]
  simp only [ofInvolution_app_hom, NatTrans.oddScale_def, MonoidalPreadditive.whiskerLeft_add,
    MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Preadditive.comp_add,
    Linear.comp_smul, h, show (-1 - 1 : R) = -2 by norm_num]

private theorem involution_triangle :
    η_ X Y ▷ X ≫ ((α_ X Y X).hom ≫ ((ofInvolution R z hz).app X Y X).hom) ≫
      X ◁ (NatTrans.oddScale z (-1 : R) Y X ≫ ε_ X Y) = (λ_ X).hom ≫ (ρ_ X).inv := by
  have h := coevaluation_whiskerRight_comp_ofInvolution_app R hz X Y =≫
    X ◁ (NatTrans.oddScale z (-1 : R) Y X ≫ ε_ X Y)
  simp only [Category.assoc] at h ⊢
  rw [h, ← MonoidalCategory.whiskerLeft_comp, ← Category.assoc (NatTrans.oddScale _ _ _ _),
    NatTrans.oddScale_comp_oddScale hz, neg_one_mul, neg_neg, NatTrans.oddScale_one,
    Category.id_comp, ExactPairing.evaluation_coevaluation]

/-- **An exact pairing in the twist by an involution.** The coevaluation of an exact pairing of `C`,
and its evaluation multiplied by `-1` on the tensor product of the odd parts of `Y` and `X`, are an
exact pairing of the twist of `C` by a monoidal involution. -/
@[implicit_reducible]
def ofInvolutionExactPairing :
    ExactPairing ((ofInvolution R z hz).toTwisted.obj X)
      ((ofInvolution R z hz).toTwisted.obj Y) :=
  (ofInvolution R z hz).exactPairingOfEvaluation X Y (NatTrans.oddScale z (-1 : R) Y X ≫ ε_ X Y)
    (by exact involution_triangle R hz X Y)

/-- The coevaluation of `ofInvolutionExactPairing` is that of `C`. -/
@[simp high]
theorem ofInvolutionExactPairing_coevaluation :
    letI := ofInvolutionExactPairing R hz X Y
    η_ ((ofInvolution R z hz).toTwisted.obj X) ((ofInvolution R z hz).toTwisted.obj Y) =
      η_ X Y := (rfl)

/-- The evaluation of `ofInvolutionExactPairing` is that of `C`, multiplied by `-1` on the tensor
product of the odd parts. -/
@[simp high]
theorem ofInvolutionExactPairing_evaluation :
    letI := ofInvolutionExactPairing R hz X Y
    ε_ ((ofInvolution R z hz).toTwisted.obj X) ((ofInvolution R z hz).toTwisted.obj Y) =
      NatTrans.oddScale z (-1 : R) Y X ≫ ε_ X Y := (rfl)

/-- If `X` is odd, then the evaluation of `ofInvolutionExactPairing` is the negative of that of
`C`. -/
theorem ofInvolutionExactPairing_evaluation_of_odd (hX : z.app X = -𝟙 X) :
    letI := ofInvolutionExactPairing R hz X Y
    ε_ ((ofInvolution R z hz).toTwisted.obj X) ((ofInvolution R z hz).toTwisted.obj Y) =
      (-ε_ X Y : Y ⊗ X ⟶ 𝟙_ C) := by
  have h : NatTrans.oddScale z (-1 : R) Y X ≫ ε_ X Y = -ε_ X Y := by
    rw [NatTrans.oddScale_def, Preadditive.add_comp, Linear.smul_comp,
      ← id_tensorHom_oddPart_comp R hz, oddPart_eq_id_of_app_eq_neg_id R hX,
      id_tensorHom_id, Category.id_comp]
    module
  exact (ofInvolutionExactPairing_evaluation R hz X Y).trans h

/-- An object with a right dual in `C` has one in the twist by a monoidal involution: the same
object, with the pairing `ofInvolutionExactPairing`. This is not an instance: if `C` is right rigid,
then `ofInvolutionRightRigidCategory` gives the same right dual. -/
-- The body is exposed: the types of the lemmas on the pairing need the dual object.
@[expose, implicit_reducible]
def ofInvolutionHasRightDual (X : C) [HasRightDual X] :
    HasRightDual ((ofInvolution R z hz).toTwisted.obj X) where
  rightDual := (ofInvolution R z hz).toTwisted.obj Xᘁ
  exact := ofInvolutionExactPairing R hz X Xᘁ

/-- An object with a left dual in `C` has one in the twist by a monoidal involution: the same
object, with the pairing `ofInvolutionExactPairing`. This is not an instance: if `C` is left rigid,
then `ofInvolutionLeftRigidCategory` gives the same left dual. -/
-- The body is exposed: the types of the lemmas on the pairing need the dual object.
@[expose, implicit_reducible]
def ofInvolutionHasLeftDual (X : C) [HasLeftDual X] :
    HasLeftDual ((ofInvolution R z hz).toTwisted.obj X) where
  leftDual := (ofInvolution R z hz).toTwisted.obj (ᘁX)
  exact := ofInvolutionExactPairing R hz (ᘁX) X

/-- The pairing of `ofInvolutionHasRightDual` is `ofInvolutionExactPairing`. -/
theorem ofInvolutionHasRightDual_exact (X : C) [HasRightDual X] :
    (ofInvolutionHasRightDual R hz X).exact = ofInvolutionExactPairing R hz X Xᘁ := (rfl)

/-- The pairing of `ofInvolutionHasLeftDual` is `ofInvolutionExactPairing`. -/
theorem ofInvolutionHasLeftDual_exact (X : C) [HasLeftDual X] :
    (ofInvolutionHasLeftDual R hz X).exact = ofInvolutionExactPairing R hz (ᘁX) X := (rfl)

/-- The right dual of one object in the twist is that in `C`. -/
@[simp]
theorem ofInvolution_rightDual (X : C) [HasRightDual X] :
    letI := ofInvolutionHasRightDual R hz X
    ((ofInvolution R z hz).toTwisted.obj X)ᘁ = (ofInvolution R z hz).toTwisted.obj Xᘁ := (rfl)

/-- The left dual of one object in the twist is that in `C`. -/
@[simp]
theorem ofInvolution_leftDual (X : C) [HasLeftDual X] :
    letI := ofInvolutionHasLeftDual R hz X
    (ᘁ((ofInvolution R z hz).toTwisted.obj X)) = (ofInvolution R z hz).toTwisted.obj (ᘁX) := (rfl)

/-- The twist of a right rigid category by a monoidal involution is right rigid. -/
instance ofInvolutionRightRigidCategory [RightRigidCategory C] :
    RightRigidCategory (ofInvolution R z hz).Twisted where
  rightDual T := ofInvolutionHasRightDual R hz ((ofInvolution R z hz).ofTwisted.obj T)

/-- The twist of a left rigid category by a monoidal involution is left rigid. -/
instance ofInvolutionLeftRigidCategory [LeftRigidCategory C] :
    LeftRigidCategory (ofInvolution R z hz).Twisted where
  leftDual T := ofInvolutionHasLeftDual R hz ((ofInvolution R z hz).ofTwisted.obj T)

/-- The right duals of the twist of a right rigid category are those of the category. -/
@[simp]
theorem ofInvolutionRightRigidCategory_rightDual [RightRigidCategory C]
    (T : (ofInvolution R z hz).Twisted) :
    Tᘁ = (ofInvolution R z hz).toTwisted.obj ((ofInvolution R z hz).ofTwisted.obj T)ᘁ := (rfl)

/-- The left duals of the twist of a left rigid category are those of the category. -/
@[simp]
theorem ofInvolutionLeftRigidCategory_leftDual [LeftRigidCategory C]
    (T : (ofInvolution R z hz).Twisted) :
    (ᘁT) = (ofInvolution R z hz).toTwisted.obj (ᘁ((ofInvolution R z hz).ofTwisted.obj T)) := (rfl)

/-- The coevaluation of an object and its right dual in the twist is that of the category. -/
@[simp]
theorem ofInvolutionRightRigidCategory_coevaluation [RightRigidCategory C]
    (T : (ofInvolution R z hz).Twisted) :
    η_ T Tᘁ = η_ ((ofInvolution R z hz).ofTwisted.obj T)
      ((ofInvolution R z hz).ofTwisted.obj T)ᘁ := (rfl)

/-- The evaluation of an object and its right dual in the twist is that of the category, multiplied
by `-1` on the tensor product of the odd parts. -/
@[simp]
theorem ofInvolutionRightRigidCategory_evaluation [RightRigidCategory C]
    (T : (ofInvolution R z hz).Twisted) :
    ε_ T Tᘁ = NatTrans.oddScale z (-1 : R) ((ofInvolution R z hz).ofTwisted.obj T)ᘁ
      ((ofInvolution R z hz).ofTwisted.obj T) ≫
        ε_ ((ofInvolution R z hz).ofTwisted.obj T) ((ofInvolution R z hz).ofTwisted.obj T)ᘁ := (rfl)

/-- The coevaluation of the left dual of an object and the object in the twist is that of the
category. -/
@[simp]
theorem ofInvolutionLeftRigidCategory_coevaluation [LeftRigidCategory C]
    (T : (ofInvolution R z hz).Twisted) :
    η_ (ᘁT) T = η_ (ᘁ((ofInvolution R z hz).ofTwisted.obj T))
      ((ofInvolution R z hz).ofTwisted.obj T) := (rfl)

/-- The evaluation of the left dual of an object and the object in the twist is that of the
category, multiplied by `-1` on the tensor product of the odd parts. -/
@[simp]
theorem ofInvolutionLeftRigidCategory_evaluation [LeftRigidCategory C]
    (T : (ofInvolution R z hz).Twisted) :
    ε_ (ᘁT) T = NatTrans.oddScale z (-1 : R) ((ofInvolution R z hz).ofTwisted.obj T)
      (ᘁ((ofInvolution R z hz).ofTwisted.obj T)) ≫
        ε_ (ᘁ((ofInvolution R z hz).ofTwisted.obj T)) ((ofInvolution R z hz).ofTwisted.obj T) :=
  (rfl)

/-- **The twist of a rigid category by a monoidal involution is rigid.** -/
instance ofInvolutionRigidCategory [RigidCategory C] :
    RigidCategory (ofInvolution R z hz).Twisted where

end Involution

end AssociatorTwist

end TauCeti
