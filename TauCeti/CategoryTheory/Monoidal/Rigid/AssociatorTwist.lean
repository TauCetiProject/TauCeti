/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.InvolutionTwist
import Mathlib.Tactic.Module

/-!
# Duals in a monoidal category with twisted associator

Let `C` be an `R`-linear monoidal category and `w` a twist of its associator
(`TauCeti.AssociatorTwist`). An exact pairing `η : 𝟙 ⟶ X ⊗ Y`, `ε : Y ⊗ X ⟶ 𝟙` of `C` is in general
not one of the twisted category, since the associator occurs in the triangle identities. This file
corrects the evaluation in two cases.

* The twist is multiplication by a unit `u` on `X ⊗ Y ⊗ X` and by `u⁻¹` on `Y ⊗ X ⊗ Y`. Then `η` and
  `u⁻¹ • ε` are an exact pairing of the twisted category
  (`TauCeti.AssociatorTwist.exactPairingOfSmul`).
* The twist is that by a monoidal involution `z` of the identity functor, for `2` invertible. Then
  `η` and `ε`, multiplied by `-1` on the tensor product of the odd parts of `Y` and `X`, are an
  exact pairing (`TauCeti.AssociatorTwist.ofInvolutionExactPairing`). So the twist of a rigid
  category by an involution is rigid.

## Main declarations

* `TauCeti.AssociatorTwist.exactPairingOfSmul`: the pairing for a scalar twist.
* `TauCeti.AssociatorTwist.ofInvolutionExactPairing`: the pairing for the twist by an involution.
* `TauCeti.AssociatorTwist.ofInvolutionRigidCategory`: the twist of a rigid category by an
  involution is rigid.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §2.10, for duals in
  a monoidal category.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

universe v u w

namespace TauCeti.AssociatorTwist

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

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

variable {u : Rˣ} (h₁ : (w.app X Y X).hom = (u : R) • 𝟙 _)
  (h₂ : (w.app Y X Y).hom = (↑u⁻¹ : R) • 𝟙 _)

include h₂ in
private theorem app_inv_eq_smul : (w.app Y X Y).inv = (u : R) • 𝟙 _ := by
  rw [← cancel_epi (w.app Y X Y).hom, Iso.hom_inv_id, h₂, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, smul_smul, Units.inv_mul, one_smul]

variable [MonoidalPreadditive C] [MonoidalLinear R C] [ExactPairing X Y]

include h₁ in
private theorem scalar_snake₁ :
    η_ X Y ▷ X ≫ ((α_ X Y X).hom ≫ (w.app X Y X).hom) ≫ X ◁ ((↑u⁻¹ : R) • ε_ X Y) =
      (λ_ X).hom ≫ (ρ_ X).inv := by
  simp [h₁, smul_smul]

include h₂ in
private theorem scalar_snake₂ :
    Y ◁ η_ X Y ≫ ((w.app Y X Y).inv ≫ (α_ Y X Y).inv) ≫ ((↑u⁻¹ : R) • ε_ X Y) ▷ Y =
      (ρ_ Y).hom ≫ (λ_ Y).inv := by
  simp [app_inv_eq_smul w X Y h₂, smul_smul]

/-- **An exact pairing in the twisted category, for a scalar twist.** If the twist is multiplication
by a unit `u` on `X ⊗ Y ⊗ X` and by `u⁻¹` on `Y ⊗ X ⊗ Y`, then the coevaluation of an exact pairing
of `C` and `u⁻¹` times its evaluation are an exact pairing of the twisted category. -/
@[implicit_reducible]
def exactPairingOfSmul : ExactPairing (w.toTwisted.obj X) (w.toTwisted.obj Y) where
  coevaluation' := η_ X Y
  evaluation' := (↑u⁻¹ : R) • ε_ X Y
  coevaluation_evaluation' := by exact scalar_snake₂ w X Y h₂
  evaluation_coevaluation' := by exact scalar_snake₁ w X Y h₁

/-- The coevaluation of `exactPairingOfSmul` is that of `C`. -/
theorem exactPairingOfSmul_coevaluation :
    letI := exactPairingOfSmul w X Y h₁ h₂
    η_ (w.toTwisted.obj X) (w.toTwisted.obj Y) = η_ X Y := (rfl)

/-- The evaluation of `exactPairingOfSmul` is `u⁻¹` times that of `C`. -/
theorem exactPairingOfSmul_evaluation :
    letI := exactPairingOfSmul w X Y h₁ h₂
    ε_ (w.toTwisted.obj X) (w.toTwisted.obj Y) = (↑u⁻¹ : R) • ε_ X Y := (rfl)

end Scalar

section Involution

variable (R : Type w) [CommRing R] [Linear R C] [Invertible (2 : R)] [MonoidalPreadditive C]
  [MonoidalLinear R C]
variable {z : 𝟭 C ⟶ 𝟭 C} [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) (X Y : C) [ExactPairing X Y]

include hz

/-- Since the unit object is even, the coevaluation lies in the products of parts of equal parities,
so that the odd part of `X` alone cuts out odd tensor odd. -/
private theorem coevaluation_comp_oddPart_tensorHom_id :
    η_ X Y ≫ (oddPart R z X ⊗ₘ 𝟙 Y) = η_ X Y ≫ (oddPart R z X ⊗ₘ oddPart R z Y) := by
  have h : η_ X Y ≫ oddPart R z (X ⊗ Y) ≫ (oddPart R z X ⊗ₘ 𝟙 Y) = 0 := by
    rw [reassoc_of% oddPart_naturality R (z := z) (η_ X Y), oddPart_tensorUnit, Limits.zero_comp]
  simp only [oddPart_tensor, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, tensorHom_comp_tensorHom, oddPart_comp_oddPart R hz, Category.id_comp,
    Category.comp_id] at h
  exact sub_eq_zero.mp (Eq.trans (by module) h)

/-- The same for the odd part of `Y`. -/
private theorem coevaluation_comp_id_tensorHom_oddPart :
    η_ X Y ≫ (𝟙 X ⊗ₘ oddPart R z Y) = η_ X Y ≫ (oddPart R z X ⊗ₘ oddPart R z Y) := by
  have h : η_ X Y ≫ oddPart R z (X ⊗ Y) ≫ (𝟙 X ⊗ₘ oddPart R z Y) = 0 := by
    rw [reassoc_of% oddPart_naturality R (z := z) (η_ X Y), oddPart_tensorUnit, Limits.zero_comp]
  simp only [oddPart_tensor, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, tensorHom_comp_tensorHom, oddPart_comp_oddPart R hz, Category.id_comp,
    Category.comp_id] at h
  exact sub_eq_zero.mp (Eq.trans (by module) h)

/-- The evaluation vanishes on products of parts of different parities, so that the odd part of `X`
alone cuts out odd tensor odd. -/
private theorem id_tensorHom_oddPart_comp_evaluation :
    (𝟙 Y ⊗ₘ oddPart R z X) ≫ ε_ X Y = (oddPart R z Y ⊗ₘ oddPart R z X) ≫ ε_ X Y := by
  have h : (𝟙 Y ⊗ₘ oddPart R z X) ≫ oddPart R z (Y ⊗ X) ≫ ε_ X Y = 0 := by
    rw [← oddPart_naturality R (z := z) (ε_ X Y), oddPart_tensorUnit, Limits.comp_zero,
      Limits.comp_zero]
  simp only [oddPart_tensor, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, tensorHom_comp_tensorHom_assoc, oddPart_comp_oddPart R hz, Category.id_comp,
    Category.comp_id] at h
  exact sub_eq_zero.mp (Eq.trans (by module) h)

private theorem coevaluation_whiskerRight_comp_oddPart :
    η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z X) =
      η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ (𝟙 X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z X) := by
  rw [← associator_naturality, ← associator_naturality, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    coevaluation_comp_id_tensorHom_oddPart R hz]

private theorem whiskerLeft_coevaluation_comp_oddPart :
    Y ◁ η_ X Y ≫ (oddPart R z Y ⊗ₘ oddPart R z X ⊗ₘ oddPart R z Y) ≫ (α_ Y X Y).inv =
      Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ((oddPart R z Y ⊗ₘ oddPart R z X) ⊗ₘ 𝟙 Y) := by
  rw [← associator_inv_naturality, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, coevaluation_comp_oddPart_tensorHom_id R hz]

private theorem involution_snake₁ :
    η_ X Y ▷ X ≫ ((α_ X Y X).hom ≫ ((ofInvolution R z hz).app X Y X).hom) ≫
      X ◁ (NatTrans.oddScale z (-1 : R) Y X ≫ ε_ X Y) = (λ_ X).hom ≫ (ρ_ X).inv := by
  have k := coevaluation_whiskerRight_comp_oddPart R hz X Y =≫ X ◁ ε_ X Y
  have hp : (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z X) ≫
      (𝟙 X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z X) =
        oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z X := by
    simp only [tensorHom_comp_tensorHom, oddPart_comp_oddPart R hz, Category.comp_id]
  simp only [Category.assoc] at k
  rw [← ExactPairing.evaluation_coevaluation X Y, ofInvolution_app_hom, NatTrans.oddScale_def,
    MonoidalCategory.whiskerLeft_comp, MonoidalPreadditive.whiskerLeft_add,
    MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, ← id_tensorHom X (_ ⊗ₘ _)]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id, Category.assoc, reassoc_of% hp, k]
  module

private theorem involution_snake₂ :
    Y ◁ η_ X Y ≫ (((ofInvolution R z hz).app Y X Y).inv ≫ (α_ Y X Y).inv) ≫
      (NatTrans.oddScale z (-1 : R) Y X ≫ ε_ X Y) ▷ Y = (ρ_ Y).hom ≫ (λ_ Y).inv := by
  have k := whiskerLeft_coevaluation_comp_oddPart R hz X Y
  have hp : ((oddPart R z Y ⊗ₘ oddPart R z X) ⊗ₘ 𝟙 Y) ≫ ((oddPart R z Y ⊗ₘ oddPart R z X) ⊗ₘ 𝟙 Y) =
      (oddPart R z Y ⊗ₘ oddPart R z X) ⊗ₘ 𝟙 Y := by
    simp only [tensorHom_comp_tensorHom, oddPart_comp_oddPart R hz, Category.id_comp]
  rw [← ExactPairing.coevaluation_evaluation X Y, ofInvolution_app_inv, NatTrans.oddScale_def,
    comp_whiskerRight, MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
    id_whiskerRight, ← tensorHom_id (_ ⊗ₘ _) Y]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.assoc, reassoc_of% k, reassoc_of% hp]
  module

/-- **An exact pairing in the twist by an involution.** The coevaluation of an exact pairing of `C`,
and its evaluation multiplied by `-1` on the tensor product of the odd parts of `Y` and `X`, are an
exact pairing of the twist of `C` by a monoidal involution. -/
@[implicit_reducible]
def ofInvolutionExactPairing :
    ExactPairing ((ofInvolution R z hz).toTwisted.obj X)
      ((ofInvolution R z hz).toTwisted.obj Y) where
  coevaluation' := η_ X Y
  evaluation' := NatTrans.oddScale z (-1 : R) Y X ≫ ε_ X Y
  coevaluation_evaluation' := by exact involution_snake₂ R hz X Y
  evaluation_coevaluation' := by exact involution_snake₁ R hz X Y

/-- The coevaluation of `ofInvolutionExactPairing` is that of `C`. -/
theorem ofInvolutionExactPairing_coevaluation :
    letI := ofInvolutionExactPairing R hz X Y
    η_ ((ofInvolution R z hz).toTwisted.obj X) ((ofInvolution R z hz).toTwisted.obj Y) =
      η_ X Y := (rfl)

/-- The evaluation of `ofInvolutionExactPairing` is that of `C`, multiplied by `-1` on the tensor
product of the odd parts. -/
theorem ofInvolutionExactPairing_evaluation :
    letI := ofInvolutionExactPairing R hz X Y
    ε_ ((ofInvolution R z hz).toTwisted.obj X) ((ofInvolution R z hz).toTwisted.obj Y) =
      NatTrans.oddScale z (-1 : R) Y X ≫ ε_ X Y := (rfl)

/-- If `X` is odd, then the evaluation of `ofInvolutionExactPairing` is the negative of that of `C`.
Its dual `Y` is then odd as well. -/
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

/-- The twist of a right rigid category by a monoidal involution is right rigid. The dual of `X` is
its dual in `C`, with the pairing `ofInvolutionExactPairing`. -/
instance ofInvolutionRightRigidCategory [RightRigidCategory C] :
    RightRigidCategory (ofInvolution R z hz).Twisted where
  rightDual X :=
    { rightDual := (ofInvolution R z hz).toTwisted.obj ((ofInvolution R z hz).ofTwisted.obj X)ᘁ
      exact := ofInvolutionExactPairing R hz ((ofInvolution R z hz).ofTwisted.obj X) _ }

/-- The twist of a left rigid category by a monoidal involution is left rigid. The dual of `X` is
its dual in `C`, with the pairing `ofInvolutionExactPairing`. -/
instance ofInvolutionLeftRigidCategory [LeftRigidCategory C] :
    LeftRigidCategory (ofInvolution R z hz).Twisted where
  leftDual X :=
    { leftDual := (ofInvolution R z hz).toTwisted.obj (ᘁ((ofInvolution R z hz).ofTwisted.obj X))
      exact := ofInvolutionExactPairing R hz _ ((ofInvolution R z hz).ofTwisted.obj X) }

/-- The right dual in the twist is that in `C`. -/
theorem ofInvolution_rightDual [RightRigidCategory C] (X : C) :
    ((ofInvolution R z hz).toTwisted.obj X)ᘁ = (ofInvolution R z hz).toTwisted.obj Xᘁ := (rfl)

/-- The left dual in the twist is that in `C`. -/
theorem ofInvolution_leftDual [LeftRigidCategory C] (X : C) :
    (ᘁ((ofInvolution R z hz).toTwisted.obj X) : (ofInvolution R z hz).Twisted) =
      (ofInvolution R z hz).toTwisted.obj (ᘁX) := (rfl)

/-- **The twist of a rigid category by a monoidal involution is rigid.** -/
instance ofInvolutionRigidCategory [RigidCategory C] :
    RigidCategory (ofInvolution R z hz).Twisted where

end Involution

end TauCeti.AssociatorTwist
