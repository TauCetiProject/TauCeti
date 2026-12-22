/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.InvolutionTwist
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Braidings twisted by a monoidal involution

Let `C` be a braided `R`-linear monoidal category, where `2` is invertible in `R`, and let `z` be a
monoidal involution of its identity functor. Multiplying the braiding by a scalar `u` on the tensor
products of odd parts, those on which `z` acts by `-1`, gives two new braidings.

* For `u = -1` it is a braiding of `C`, the **super braiding**, given by the Koszul sign rule
  (`TauCeti.superBraidedCategory`). It is symmetric when that of `C` is
  (`TauCeti.superSymmetricCategory`).
* For `u ^ 2 = -1` it is a braiding of the twist of `C` by `z`
  (`TauCeti.AssociatorTwist.ofInvolutionBraidedCategory`): the pair of the 3-cocycle
  `(-1) ^ (a * b * c)` and of `u ^ (a * b)` is an abelian 3-cocycle of `ℤ/2`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, §8.4, for abelian 3-cocycles.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

universe v u w

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] {R : Type w} [CommRing R] [Linear R C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C] [Invertible (2 : R)]

/-- Multiplication by `s` on the tensor product of the odd parts of `X` and `Y`, and by `1` on the
other parts. -/
def oddScale (z : 𝟭 C ⟶ 𝟭 C) (s : R) (X Y : C) : X ⊗ Y ⟶ X ⊗ Y :=
  𝟙 (X ⊗ Y) + (s - 1) • (oddPart R z X ⊗ₘ oddPart R z Y)

variable {z : 𝟭 C ⟶ 𝟭 C}

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
theorem oddScale_def (s : R) (X Y : C) :
    oddScale z s X Y = 𝟙 (X ⊗ Y) + (s - 1) • (oddPart R z X ⊗ₘ oddPart R z Y) := (rfl)

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
@[simp]
theorem oddScale_one (X Y : C) : oddScale z (1 : R) X Y = 𝟙 (X ⊗ Y) := by
  rw [oddScale_def, sub_self, zero_smul, add_zero]

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
theorem oddScale_comp_oddScale (hz : z ≫ z = 𝟙 _) (s t : R) (X Y : C) :
    oddScale z s X Y ≫ oddScale z t X Y = oddScale z (s * t) X Y := by
  simp only [oddScale_def, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id, tensorHom_comp_tensorHom,
    oddPart_comp_oddPart R hz]
  module

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
@[reassoc]
theorem tensorHom_comp_oddScale (s : R) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ oddScale z s X' Y' = oddScale z s X Y ≫ (f ⊗ₘ g) := by
  simp only [oddScale_def, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id, tensorHom_comp_tensorHom,
    oddPart_naturality]

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- On two odd objects `oddScale` is multiplication by the scalar. -/
theorem oddScale_eq_smul_id_of_odd (s : R) {X Y : C} (hX : z.app X = -𝟙 X) (hY : z.app Y = -𝟙 Y) :
    oddScale z s X Y = s • 𝟙 (X ⊗ Y) := by
  rw [oddScale_def, oddPart_eq_id_of_app_eq_neg_id R hX, oddPart_eq_id_of_app_eq_neg_id R hY,
    id_tensorHom_id]
  module

section Braided

variable [BraidedCategory C]

/-- The braiding followed by multiplication by `s` on odd tensor odd. -/
private def scaled (z : 𝟭 C ⟶ 𝟭 C) (s : R) (X Y : C) : X ⊗ Y ⟶ Y ⊗ X :=
  (β_ X Y).hom ≫ oddScale z s Y X

/-- The automorphism `1 + t • (p ⊗ p ⊗ p)` by which the associator is multiplied. -/
private def cocycle (z : 𝟭 C ⟶ 𝟭 C) (t : R) (X Y Z : C) : X ⊗ Y ⊗ Z ⟶ X ⊗ Y ⊗ Z :=
  𝟙 _ + t • (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z)

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
private theorem scaled_natural (s : R) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ scaled z s X' Y' = scaled z s X Y ≫ (g ⊗ₘ f) := by
  rw [scaled, scaled, BraidedCategory.braiding_naturality_assoc, tensorHom_comp_oddScale,
    Category.assoc]

private theorem hexagon_forward_left [NatTrans.IsMonoidal z] (s t : R) (X Y Z : C) :
    ((α_ X Y Z).hom ≫ cocycle z t X Y Z) ≫ scaled z s X (Y ⊗ Z) ≫
      (α_ Y Z X).hom ≫ cocycle z t Y Z X =
      ((α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom) ≫ cocycle z t Y Z X ≫
      (𝟙 _ + (s - 1) • ((oddPart R z Y ⊗ₘ 𝟙 Z ⊗ₘ oddPart R z X) +
        (𝟙 Y ⊗ₘ oddPart R z Z ⊗ₘ oddPart R z X) +
        (-2 : R) • (oddPart R z Y ⊗ₘ oddPart R z Z ⊗ₘ oddPart R z X))) ≫
      cocycle z t Y Z X := by
  have e₁ (f : X ⟶ X) (g : Y ⟶ Y) (k : Z ⟶ Z) :
      (f ⊗ₘ g ⊗ₘ k) ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
        ((β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom) ≫ (g ⊗ₘ k ⊗ₘ f) := by
    rw [BraidedCategory.braiding_naturality_assoc, associator_naturality, Category.assoc]
  have d₁ : cocycle z t X Y Z ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom) ≫ cocycle z t Y Z X := by
    simp only [cocycle, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id, e₁]
  have d₂ : oddScale z s (Y ⊗ Z) X ≫ (α_ Y Z X).hom = (α_ Y Z X).hom ≫ (𝟙 _ + (s - 1) •
      ((oddPart R z Y ⊗ₘ 𝟙 Z ⊗ₘ oddPart R z X) + (𝟙 Y ⊗ₘ oddPart R z Z ⊗ₘ oddPart R z X) +
        (-2 : R) • (oddPart R z Y ⊗ₘ oddPart R z Z ⊗ₘ oddPart R z X))) := by
    simp only [oddScale_def, oddPart_tensor, MonoidalPreadditive.add_tensor, smul_tensorHom,
      Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      associator_naturality, Category.id_comp, Category.comp_id]
  simp only [scaled, Category.assoc] at d₁ ⊢
  rw [reassoc_of% d₂, reassoc_of% d₁]

private theorem hexagon_forward_right (s t : R) (X Y Z : C) :
    scaled z s X Y ▷ Z ≫ ((α_ Y X Z).hom ≫ cocycle z t Y X Z) ≫ Y ◁ scaled z s X Z =
      ((β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom) ≫
      (𝟙 _ + (s - 1) • (oddPart R z Y ⊗ₘ 𝟙 Z ⊗ₘ oddPart R z X)) ≫ cocycle z t Y Z X ≫
        (𝟙 _ + (s - 1) • (𝟙 Y ⊗ₘ oddPart R z Z ⊗ₘ oddPart R z X)) := by
  have e₂ (f : X ⟶ X) (g : Y ⟶ Y) :
      (g ⊗ₘ f) ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom =
        ((α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom) ≫ (g ⊗ₘ 𝟙 Z ⊗ₘ f) := by
    simp only [← tensorHom_id, ← id_tensorHom, associator_naturality_assoc, Category.assoc,
      tensorHom_comp_tensorHom, BraidedCategory.braiding_naturality, Category.comp_id,
      Category.id_comp]
  have e₃ (f : X ⟶ X) (g : Y ⟶ Y) (k : Z ⟶ Z) :
      (g ⊗ₘ f ⊗ₘ k) ≫ Y ◁ (β_ X Z).hom = Y ◁ (β_ X Z).hom ≫ (g ⊗ₘ k ⊗ₘ f) := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, BraidedCategory.braiding_naturality,
      Category.comp_id, Category.id_comp]
  have d₃ : oddScale z s Y X ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom =
      ((α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom) ≫
        (𝟙 _ + (s - 1) • (oddPart R z Y ⊗ₘ 𝟙 Z ⊗ₘ oddPart R z X)) := by
    simp only [oddScale_def, MonoidalPreadditive.add_whiskerRight,
      MonoidalLinear.smul_whiskerRight, id_whiskerRight, Preadditive.add_comp,
      Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, e₂, Category.id_comp,
      Category.comp_id]
  have d₄ : cocycle z t Y X Z ≫ Y ◁ (β_ X Z).hom = Y ◁ (β_ X Z).hom ≫ cocycle z t Y Z X := by
    simp only [cocycle, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id, e₃]
  have d₅ : Y ◁ oddScale z s Z X =
      𝟙 _ + (s - 1) • (𝟙 Y ⊗ₘ oddPart R z Z ⊗ₘ oddPart R z X) := by
    rw [oddScale_def, MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_id, id_tensorHom]
  rw [scaled, scaled, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, d₅]
  simp only [Category.assoc] at d₃ ⊢
  rw [reassoc_of% d₄, reassoc_of% d₃]

private theorem hexagon_forward' [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) {s t : R}
    (h : s ^ 2 = 1 + t) (X Y Z : C) :
    ((α_ X Y Z).hom ≫ cocycle z t X Y Z) ≫ scaled z s X (Y ⊗ Z) ≫
        (α_ Y Z X).hom ≫ cocycle z t Y Z X =
      scaled z s X Y ▷ Z ≫ ((α_ Y X Z).hom ≫ cocycle z t Y X Z) ≫ Y ◁ scaled z s X Z := by
  rw [hexagon_forward_left, hexagon_forward_right, BraidedCategory.hexagon_forward]
  congr 1
  simp only [cocycle, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id, tensorHom_comp_tensorHom,
    oddPart_comp_oddPart R hz, smul_add, smul_smul]
  match_scalars
  all_goals first
    | ring1
    | linear_combination (-(1 + t)) * h

/-- `cocycle` with the other bracketing. -/
private def cocycle' (z : 𝟭 C ⟶ 𝟭 C) (t : R) (X Y Z : C) : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z :=
  𝟙 _ + t • ((oddPart R z X ⊗ₘ oddPart R z Y) ⊗ₘ oddPart R z Z)

private theorem hexagon_reverse_left [NatTrans.IsMonoidal z] (s t : R) (X Y Z : C) :
    (cocycle z t X Y Z ≫ (α_ X Y Z).inv) ≫ scaled z s (X ⊗ Y) Z ≫
      cocycle z t Z X Y ≫ (α_ Z X Y).inv =
      ((α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv) ≫ cocycle' z t Z X Y ≫
      (𝟙 _ + (s - 1) • (((oddPart R z Z ⊗ₘ oddPart R z X) ⊗ₘ 𝟙 Y) +
        ((oddPart R z Z ⊗ₘ 𝟙 X) ⊗ₘ oddPart R z Y) +
        (-2 : R) • ((oddPart R z Z ⊗ₘ oddPart R z X) ⊗ₘ oddPart R z Y))) ≫ cocycle' z t Z X Y := by
  have e₁ (f : X ⟶ X) (g : Y ⟶ Y) (k : Z ⟶ Z) :
      (f ⊗ₘ g ⊗ₘ k) ≫ (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
        ((α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv) ≫ ((k ⊗ₘ f) ⊗ₘ g) := by
    rw [associator_inv_naturality_assoc, BraidedCategory.braiding_naturality_assoc,
      associator_inv_naturality]
    simp only [Category.assoc]
  have d₁ : cocycle z t X Y Z ≫ (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      ((α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv) ≫ cocycle' z t Z X Y := by
    simp only [cocycle', cocycle, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id, e₁]
  have d₂ : oddScale z s Z (X ⊗ Y) ≫ (α_ Z X Y).inv = (α_ Z X Y).inv ≫ (𝟙 _ + (s - 1) •
      (((oddPart R z Z ⊗ₘ oddPart R z X) ⊗ₘ 𝟙 Y) + ((oddPart R z Z ⊗ₘ 𝟙 X) ⊗ₘ oddPart R z Y) +
        (-2 : R) • ((oddPart R z Z ⊗ₘ oddPart R z X) ⊗ₘ oddPart R z Y))) := by
    simp only [oddScale_def, oddPart_tensor, MonoidalPreadditive.tensor_add, tensorHom_smul,
      Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      associator_inv_naturality, Category.id_comp, Category.comp_id]
  have d₃ : cocycle z t Z X Y ≫ (α_ Z X Y).inv = (α_ Z X Y).inv ≫ cocycle' z t Z X Y := by
    simp only [cocycle', cocycle, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id, associator_inv_naturality]
  rw [d₃]
  simp only [scaled, Category.assoc] at d₁ ⊢
  rw [reassoc_of% d₂, reassoc_of% d₁]

private theorem hexagon_reverse_right (s t : R) (X Y Z : C) :
    X ◁ scaled z s Y Z ≫ (cocycle z t X Z Y ≫ (α_ X Z Y).inv) ≫ scaled z s X Z ▷ Y =
      (X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y) ≫
      (𝟙 _ + (s - 1) • ((oddPart R z Z ⊗ₘ 𝟙 X) ⊗ₘ oddPart R z Y)) ≫ cocycle' z t Z X Y ≫
        (𝟙 _ + (s - 1) • ((oddPart R z Z ⊗ₘ oddPart R z X) ⊗ₘ 𝟙 Y)) := by
  have e₂ (f : X ⟶ X) (g : Y ⟶ Y) (k : Z ⟶ Z) :
      (f ⊗ₘ k ⊗ₘ g) ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y =
        ((α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y) ≫ ((k ⊗ₘ f) ⊗ₘ g) := by
    simp only [← tensorHom_id, associator_inv_naturality_assoc, Category.assoc,
      tensorHom_comp_tensorHom, BraidedCategory.braiding_naturality, Category.comp_id,
      Category.id_comp]
  have d₄ : X ◁ oddScale z s Z Y ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y =
      ((α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y) ≫
        (𝟙 _ + (s - 1) • ((oddPart R z Z ⊗ₘ 𝟙 X) ⊗ₘ oddPart R z Y)) := by
    have h : X ◁ (oddPart R z Z ⊗ₘ oddPart R z Y) = 𝟙 X ⊗ₘ oddPart R z Z ⊗ₘ oddPart R z Y :=
      (id_tensorHom _ _).symm
    simp only [oddScale_def, MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_id, h, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul, e₂, Category.id_comp, Category.comp_id]
  have d₅ : cocycle z t X Z Y ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y =
      ((α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y) ≫ cocycle' z t Z X Y := by
    simp only [cocycle', cocycle, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id, e₂]
  have d₆ : oddScale z s Z X ▷ Y =
      𝟙 _ + (s - 1) • ((oddPart R z Z ⊗ₘ oddPart R z X) ⊗ₘ 𝟙 Y) := by
    rw [oddScale_def, MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
      id_whiskerRight, tensorHom_id]
  rw [scaled, scaled, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, d₆]
  simp only [Category.assoc] at d₄ d₅ ⊢
  rw [reassoc_of% d₅, reassoc_of% d₄]

private theorem hexagon_reverse' [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) {s t : R}
    (h : s ^ 2 = 1 + t) (X Y Z : C) :
    (cocycle z t X Y Z ≫ (α_ X Y Z).inv) ≫ scaled z s (X ⊗ Y) Z ≫
        cocycle z t Z X Y ≫ (α_ Z X Y).inv =
      X ◁ scaled z s Y Z ≫ (cocycle z t X Z Y ≫ (α_ X Z Y).inv) ≫ scaled z s X Z ▷ Y := by
  rw [hexagon_reverse_left, hexagon_reverse_right, BraidedCategory.hexagon_reverse]
  congr 1
  simp only [cocycle', Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id, tensorHom_comp_tensorHom,
    oddPart_comp_oddPart R hz, smul_add, smul_smul]
  match_scalars
  all_goals first
    | ring1
    | linear_combination (-(1 + t)) * h

/-- The braiding multiplied by `s` on odd tensor odd, for `s` with inverse `s'`. -/
private def scaledIso (hz : z ≫ z = 𝟙 _) {s s' : R} (h : s * s' = 1) (X Y : C) :
    X ⊗ Y ≅ Y ⊗ X :=
  β_ X Y ≪≫
    { hom := oddScale z s Y X
      inv := oddScale z s' Y X
      hom_inv_id := by rw [oddScale_comp_oddScale hz, h, oddScale_one]
      inv_hom_id := by rw [oddScale_comp_oddScale hz, mul_comm, h, oddScale_one] }

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
private theorem scaledIso_hom (hz : z ≫ z = 𝟙 _) {s s' : R} (h : s * s' = 1) (X Y : C) :
    (scaledIso hz h X Y).hom = scaled z s X Y := rfl

omit [BraidedCategory C] in
private theorem cocycle_neg_two [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) (X Y Z : C) :
    cocycle z (-2 : R) X Y Z = ((AssociatorTwist.ofInvolution R z hz).app X Y Z).hom := by
  rw [AssociatorTwist.ofInvolution_app_hom, cocycle]

omit [BraidedCategory C] in
private theorem cocycle_neg_two' [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) (X Y Z : C) :
    cocycle z (-2 : R) X Y Z = ((AssociatorTwist.ofInvolution R z hz).app X Y Z).inv := by
  rw [AssociatorTwist.ofInvolution_app_inv, cocycle]

omit [MonoidalPreadditive C] [MonoidalLinear R C] [BraidedCategory C] in
private theorem cocycle_zero (X Y Z : C) : cocycle z (0 : R) X Y Z = 𝟙 _ := by
  rw [cocycle, zero_smul, add_zero]

private theorem hexagon_forward_neg_one [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) (X Y Z : C) :
    (α_ X Y Z).hom ≫ scaled z (-1 : R) X (Y ⊗ Z) ≫ (α_ Y Z X).hom =
      scaled z (-1 : R) X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ scaled z (-1 : R) X Z := by
  simpa only [cocycle_zero, Category.comp_id] using
    hexagon_forward' (z := z) hz (s := (-1 : R)) (t := 0) (by ring) X Y Z

private theorem hexagon_reverse_neg_one [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) (X Y Z : C) :
    (α_ X Y Z).inv ≫ scaled z (-1 : R) (X ⊗ Y) Z ≫ (α_ Z X Y).inv =
      X ◁ scaled z (-1 : R) Y Z ≫ (α_ X Z Y).inv ≫ scaled z (-1 : R) X Z ▷ Y := by
  simpa only [cocycle_zero, Category.id_comp] using
    hexagon_reverse' (z := z) hz (s := (-1 : R)) (t := 0) (by ring) X Y Z

private theorem hexagon_forward_twist [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) {s : R}
    (hs : s ^ 2 = -1) (X Y Z : C) :
    ((α_ X Y Z).hom ≫ ((AssociatorTwist.ofInvolution R z hz).app X Y Z).hom) ≫
        scaled z s X (Y ⊗ Z) ≫
          (α_ Y Z X).hom ≫ ((AssociatorTwist.ofInvolution R z hz).app Y Z X).hom =
      scaled z s X Y ▷ Z ≫
        ((α_ Y X Z).hom ≫ ((AssociatorTwist.ofInvolution R z hz).app Y X Z).hom) ≫
          Y ◁ scaled z s X Z := by
  simp only [← cocycle_neg_two]
  exact hexagon_forward' hz (by rw [hs]; ring) X Y Z

private theorem hexagon_reverse_twist [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) {s : R}
    (hs : s ^ 2 = -1) (X Y Z : C) :
    (((AssociatorTwist.ofInvolution R z hz).app X Y Z).inv ≫ (α_ X Y Z).inv) ≫
        scaled z s (X ⊗ Y) Z ≫
          ((AssociatorTwist.ofInvolution R z hz).app Z X Y).inv ≫ (α_ Z X Y).inv =
      X ◁ scaled z s Y Z ≫
        (((AssociatorTwist.ofInvolution R z hz).app X Z Y).inv ≫ (α_ X Z Y).inv) ≫
          scaled z s X Z ▷ Y := by
  simp only [← cocycle_neg_two']
  exact hexagon_reverse' hz (by rw [hs]; ring) X Y Z

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
private theorem scaled_natural_left (s : R) {X Y : C} (f : X ⟶ Y) (Z : C) :
    f ▷ Z ≫ scaled z s Y Z = scaled z s X Z ≫ Z ◁ f := by
  simpa only [tensorHom_id, id_tensorHom] using scaled_natural (z := z) s f (𝟙 Z)

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
private theorem scaled_natural_right (s : R) (X : C) {Y Z : C} (f : Y ⟶ Z) :
    X ◁ f ≫ scaled z s X Z = scaled z s X Y ≫ f ▷ X := by
  simpa only [tensorHom_id, id_tensorHom] using scaled_natural (z := z) s (𝟙 X) f

variable (R z) in
/-- **The super braiding**: the braiding of `C` multiplied by `-1` on the tensor product of the odd
parts, for a monoidal involution `z` of the identity functor. -/
@[implicit_reducible]
def superBraidedCategory [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) : BraidedCategory C where
  braiding X Y := scaledIso hz (s := (-1 : R)) (s' := -1) (by ring) X Y
  braiding_naturality_right X _ _ f := by
    simpa only [scaledIso_hom] using scaled_natural_right (-1 : R) X f
  braiding_naturality_left f Z := by
    simpa only [scaledIso_hom] using scaled_natural_left (-1 : R) f Z
  hexagon_forward X Y Z := by
    simpa only [scaledIso_hom] using hexagon_forward_neg_one hz X Y Z
  hexagon_reverse X Y Z := by
    simpa only [scaledIso_hom] using hexagon_reverse_neg_one hz X Y Z

@[simp]
theorem superBraidedCategory_braiding_hom [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) (X Y : C) :
    ((superBraidedCategory R z hz).braiding X Y).hom = (β_ X Y).hom ≫ oddScale z (-1 : R) Y X :=
  (rfl)

@[simp]
theorem superBraidedCategory_braiding_inv [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) (X Y : C) :
    ((superBraidedCategory R z hz).braiding X Y).inv = oddScale z (-1 : R) Y X ≫ (β_ X Y).inv :=
  (rfl)

variable (R z) in
/-- **The braiding of the twist by an involution.** If `s ^ 2 = -1`, then the braiding of `C`
multiplied by `s` on the tensor product of the odd parts is a braiding of the twist of `C` by the
sign `(-1) ^ (a * b * c)`. -/
@[implicit_reducible]
def AssociatorTwist.ofInvolutionBraidedCategory [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) {s : R}
    (hs : s ^ 2 = -1) : BraidedCategory (AssociatorTwist.ofInvolution R z hz).Twisted where
  braiding X Y :=
    letI e : ((X : C) ⊗ (Y : C) : C) ≅ (Y : C) ⊗ (X : C) :=
      scaledIso hz (s := s) (s' := -s) (by linear_combination -hs) X Y
    { hom := e.hom
      inv := e.inv
      hom_inv_id := by exact e.hom_inv_id
      inv_hom_id := by exact e.inv_hom_id }
  -- The category structure, the tensor product and the whiskerings of the twist are those of `C`,
  -- and its associator is given by `AssociatorTwist.associator_hom` and `associator_inv`. So the
  -- fields are statements about morphisms of `C`.
  braiding_naturality_right X _ _ f := by exact scaled_natural_right (C := C) s X f
  braiding_naturality_left f Z := by exact scaled_natural_left (C := C) s f Z
  hexagon_forward X Y Z := by exact hexagon_forward_twist (C := C) hz hs X Y Z
  hexagon_reverse X Y Z := by exact hexagon_reverse_twist (C := C) hz hs X Y Z

@[simp]
theorem AssociatorTwist.ofInvolutionBraidedCategory_braiding_hom [NatTrans.IsMonoidal z]
    (hz : z ≫ z = 𝟙 _) {s : R} (hs : s ^ 2 = -1)
    (X Y : (AssociatorTwist.ofInvolution R z hz).Twisted) :
    ((ofInvolutionBraidedCategory R z hz hs).braiding X Y).hom =
      (BraidedCategory.braiding (C := C) X Y).hom ≫ oddScale (C := C) z s Y X :=
  (rfl)

@[simp]
theorem AssociatorTwist.ofInvolutionBraidedCategory_braiding_inv [NatTrans.IsMonoidal z]
    (hz : z ≫ z = 𝟙 _) {s : R} (hs : s ^ 2 = -1)
    (X Y : (AssociatorTwist.ofInvolution R z hz).Twisted) :
    ((ofInvolutionBraidedCategory R z hz hs).braiding X Y).inv =
      oddScale (C := C) z (-s) Y X ≫ (BraidedCategory.braiding (C := C) X Y).inv :=
  (rfl)

end Braided

section Symmetric

variable [SymmetricCategory C]

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- In a symmetric category, the square of the braiding multiplied by `s` on odd tensor odd is
multiplication by `s * s` there. -/
private theorem scaled_comp_scaled (hz : z ≫ z = 𝟙 _) (s : R) (X Y : C) :
    scaled z s X Y ≫ scaled z s Y X = oddScale z (s * s) X Y := by
  have h : (β_ X Y).hom ≫ oddScale z s Y X = oddScale z s X Y ≫ (β_ X Y).hom := by
    simp only [oddScale_def, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id, BraidedCategory.braiding_naturality]
  rw [scaled, scaled, h, Category.assoc, SymmetricCategory.symmetry_assoc,
    oddScale_comp_oddScale hz]

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- If `s ^ 2 = -1`, that square is `-1` for two odd objects. -/
private theorem scaled_comp_scaled_of_odd (hz : z ≫ z = 𝟙 _) {s : R} (hs : s ^ 2 = -1) {X Y : C}
    (hX : z.app X = -𝟙 X) (hY : z.app Y = -𝟙 Y) :
    scaled z s X Y ≫ scaled z s Y X = -𝟙 (X ⊗ Y) := by
  rw [scaled_comp_scaled hz, ← sq, hs, oddScale_eq_smul_id_of_odd (-1 : R) hX hY, neg_smul,
    one_smul]

variable (R z) in
/-- The super braiding of a symmetric category is symmetric. -/
@[implicit_reducible]
def superSymmetricCategory [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) : SymmetricCategory C where
  toBraidedCategory := superBraidedCategory R z hz
  symmetry X Y := by
    have h : scaled z (-1 : R) X Y ≫ scaled z (-1 : R) Y X = 𝟙 (X ⊗ Y) := by
      rw [scaled_comp_scaled hz, neg_one_mul, neg_neg, oddScale_one]
    simpa only [superBraidedCategory_braiding_hom, scaled] using h

/-- The braiding of the super symmetric structure is the super braiding. -/
@[simp]
theorem superSymmetricCategory_toBraidedCategory [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) :
    (superSymmetricCategory R z hz).toBraidedCategory = superBraidedCategory R z hz := (rfl)

/-- If `s ^ 2 = -1` and `C` is symmetric, then the square of the braiding of the twist of `C` is
`-1` on the tensor product of two odd objects. So this braiding is not symmetric if `C` has odd
objects `X` and `Y` for which `𝟙 (X ⊗ Y) ≠ -𝟙 (X ⊗ Y)`. -/
theorem AssociatorTwist.ofInvolutionBraidedCategory_braiding_comp_braiding
    [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _) {s : R} (hs : s ^ 2 = -1)
    {X Y : (AssociatorTwist.ofInvolution R z hz).Twisted} (hX : z.app (X : C) = -𝟙 (X : C))
    (hY : z.app (Y : C) = -𝟙 (Y : C)) :
    ((ofInvolutionBraidedCategory R z hz hs).braiding X Y).hom ≫
      ((ofInvolutionBraidedCategory R z hz hs).braiding Y X).hom = -𝟙 (X ⊗ Y) := by
  -- The braiding of the twist is a composite in `C`: `ofInvolutionBraidedCategory_braiding_hom`.
  exact scaled_comp_scaled_of_odd (C := C) hz hs hX hY

end Symmetric

end TauCeti
