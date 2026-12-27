/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.InvolutionTwist
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.Module
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

/-!
# Duals in a monoidal category with twisted associator

Let `w` be a twist of the associator of a monoidal category `C` (`TauCeti.AssociatorTwist`). An
exact pairing `η : 𝟙 ⟶ X ⊗ Y`, `ε : Y ⊗ X ⟶ 𝟙` of `C` need not be one of the twisted category,
since the associator occurs in the triangle identities. If the triangle identity on `X` holds in
the twisted category for `η` and some `ε' : Y ⊗ X ⟶ 𝟙`, then so does the one on `Y`, and `η` and
`ε'` are an exact pairing of the twisted category
(`TauCeti.AssociatorTwist.exactPairingOfEvaluation`). This file corrects the evaluation in two
cases, for a linear category `C`.

* The twist is multiplication by a unit `u` on `X ⊗ Y ⊗ X`. Then `η` and `u⁻¹ • ε` are an exact
  pairing of the twisted category (`TauCeti.AssociatorTwist.exactPairingOfSmul`).
* The twist is that by a monoidal involution `z` of the identity functor, for `2` invertible. Then
  `η` and `ε`, multiplied by `-1` on the tensor product of the odd parts of `Y` and `X`, are an
  exact pairing (`TauCeti.AssociatorTwist.ofInvolutionExactPairing`). So the twist of a rigid
  category by an involution is rigid.

## Main declarations

* `TauCeti.coevaluation_comp_whiskerLeft_triangle`: in any monoidal category, the triangle identity
  on `X` implies that the coevaluation absorbs the composite of the one on `Y`.
* `TauCeti.AssociatorTwist.exactPairingOfEvaluation`: the pairing given by a corrected evaluation.
* `TauCeti.AssociatorTwist.exactPairingOfSmul`: the pairing for a scalar twist.
* `TauCeti.AssociatorTwist.ofInvolutionExactPairing`: the pairing for the twist by an involution.
* `TauCeti.AssociatorTwist.ofInvolutionHasRightDual`,
  `TauCeti.AssociatorTwist.ofInvolutionHasLeftDual`: the duals of one object in that twist.
* `TauCeti.AssociatorTwist.ofInvolutionRigidCategory`: the twist of a rigid category by an
  involution is rigid.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §2.10, for duals in
  a monoidal category.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

universe v u w

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- If `η` and `ε` satisfy the triangle identity on `X`, then `η` absorbs the composite of the
triangle identity on `Y`, as an endomorphism of `Y`. -/
theorem coevaluation_comp_whiskerLeft_triangle {X Y : C} (η : 𝟙_ C ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ C)
    (h : η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε = (λ_ X).hom ≫ (ρ_ X).inv) :
    η ≫ X ◁ ((ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X Y).inv ≫ ε ▷ Y ≫ (λ_ Y).hom) = η := by
  calc
    _ = 𝟙 _ ⊗≫ (η ▷ 𝟙_ C ≫ (X ⊗ Y) ◁ η) ⊗≫ X ◁ ε ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η ≫ η ▷ (X ⊗ Y)) ⊗≫ X ◁ ε ▷ Y ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = η ⊗≫ (η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε) ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = η := by rw [h]; monoidal

namespace AssociatorTwist

section Evaluation

variable (w : AssociatorTwist C) (X Y : C) [ExactPairing X Y] (ε' : Y ⊗ X ⟶ 𝟙_ C)
  (h : η_ X Y ▷ X ≫ ((α_ X Y X).hom ≫ (w.app X Y X).hom) ≫ X ◁ ε' = (λ_ X).hom ≫ (ρ_ X).inv)

include h in
private theorem evaluation_triangle :
    Y ◁ η_ X Y ≫ ((w.app Y X Y).inv ≫ (α_ Y X Y).inv) ≫ ε' ▷ Y = (ρ_ Y).hom ≫ (λ_ Y).inv := by
  have e : (ρ_ Y).inv ≫ Y ◁ η_ X Y ≫ ((w.app Y X Y).inv ≫ (α_ Y X Y).inv) ≫ ε' ▷ Y ≫
      (λ_ Y).hom = 𝟙 Y := by
    -- The data of the twisted category are those of `C`, with the associator of `associator_hom`.
    have t := coevaluation_comp_whiskerLeft_triangle (C := w.Twisted) (X := w.toTwisted.obj X)
      (Y := w.toTwisted.obj Y) (by exact η_ X Y) (by exact ε') (by exact h)
    refine ExactPairing.rightDualHom_ext (X := X) ?_
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact t
  rw [← cancel_epi (ρ_ Y).inv, ← cancel_mono (λ_ Y).hom]
  simpa using e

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

/-- The product of the projection onto the odd part of `X ⊗ Y` and the one onto `X` tensor the odd
part of `Y` is the projection onto the even part of `X` tensor the odd part of `Y`. -/
private theorem oddPart_tensor_comp_id_tensorHom (X Y : C) :
    oddPart R z (X ⊗ Y) ≫ (𝟙 X ⊗ₘ oddPart R z Y) =
      (𝟙 X ⊗ₘ oddPart R z Y) - (oddPart R z X ⊗ₘ oddPart R z Y) := by
  simp only [oddPart_tensor, Preadditive.add_comp, Linear.smul_comp, tensorHom_comp_tensorHom,
    oddPart_comp_oddPart R hz, Category.id_comp, Category.comp_id]
  module

/-- The coevaluation vanishes on the even part of `X` tensor the odd part of `Y`, since the unit
object is even. -/
private theorem coevaluation_comp_id_tensorHom_oddPart :
    η_ X Y ≫ (𝟙 X ⊗ₘ oddPart R z Y) = η_ X Y ≫ (oddPart R z X ⊗ₘ oddPart R z Y) := by
  rw [← sub_eq_zero, ← Preadditive.comp_sub, ← oddPart_tensor_comp_id_tensorHom R hz,
    reassoc_of% oddPart_naturality R (z := z) (η_ X Y), oddPart_tensorUnit, Limits.zero_comp]

/-- The evaluation vanishes on the even part of `Y` tensor the odd part of `X`. -/
private theorem id_tensorHom_oddPart_comp_evaluation :
    (𝟙 Y ⊗ₘ oddPart R z X) ≫ ε_ X Y = (oddPart R z Y ⊗ₘ oddPart R z X) ≫ ε_ X Y := by
  rw [← sub_eq_zero, ← Preadditive.sub_comp, ← oddPart_tensor_comp_id_tensorHom R hz,
    ← oddPart_naturality R (z := z) (𝟙 Y ⊗ₘ oddPart R z X), Category.assoc,
    ← oddPart_naturality R (z := z) (ε_ X Y), oddPart_tensorUnit, Limits.comp_zero,
    Limits.comp_zero]

/-- After the coevaluation, the twist on `X ⊗ Y ⊗ X` is the sign on the odd parts of `Y` and the
second `X`. -/
private theorem coevaluation_whiskerRight_comp_ofInvolution_app :
    η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ ((ofInvolution R z hz).app X Y X).hom =
      η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ NatTrans.oddScale z (-1 : R) Y X := by
  have h : η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z X) =
      η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ (oddPart R z Y ⊗ₘ oddPart R z X) := by
    rw [← id_tensorHom, ← associator_naturality, ← associator_naturality, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      coevaluation_comp_id_tensorHom_oddPart R hz]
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
      ← id_tensorHom_oddPart_comp_evaluation R hz, oddPart_eq_id_of_app_eq_neg_id R hX,
      id_tensorHom_id, Category.id_comp]
    module
  exact (ofInvolutionExactPairing_evaluation R hz X Y).trans h

/-- An object with a right dual in `C` has one in the twist by a monoidal involution: the same
object, with the pairing `ofInvolutionExactPairing`. This is not an instance: if `C` is right rigid,
then `ofInvolutionRightRigidCategory` gives the same right dual. -/
@[implicit_reducible]
def ofInvolutionHasRightDual (X : C) [HasRightDual X] :
    HasRightDual ((ofInvolution R z hz).toTwisted.obj X) where
  rightDual := (ofInvolution R z hz).toTwisted.obj Xᘁ
  exact := ofInvolutionExactPairing R hz X Xᘁ

/-- An object with a left dual in `C` has one in the twist by a monoidal involution: the same
object, with the pairing `ofInvolutionExactPairing`. This is not an instance: if `C` is left rigid,
then `ofInvolutionLeftRigidCategory` gives the same left dual. -/
@[implicit_reducible]
def ofInvolutionHasLeftDual (X : C) [HasLeftDual X] :
    HasLeftDual ((ofInvolution R z hz).toTwisted.obj X) where
  leftDual := (ofInvolution R z hz).toTwisted.obj (ᘁX)
  exact := ofInvolutionExactPairing R hz (ᘁX) X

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

/-- **The twist of a rigid category by a monoidal involution is rigid.** -/
instance ofInvolutionRigidCategory [RigidCategory C] :
    RigidCategory (ofInvolution R z hz).Twisted where

end Involution

end AssociatorTwist

end TauCeti
