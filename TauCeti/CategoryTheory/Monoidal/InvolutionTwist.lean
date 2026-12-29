/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.OddPart
public import TauCeti.CategoryTheory.Monoidal.DoubleTwist
public import TauCeti.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.CategoryTheory.Monoidal.Category
import TauCeti.CategoryTheory.Monoidal.Functor.Naturality

/-!
# The twist of a linear monoidal category by a monoidal involution

Let `C` be an `R`-linear monoidal category, where `2` is invertible in `R`, and let `z` be a
monoidal natural endomorphism of the identity functor with `z ≫ z = 𝟙`. Then
`p X = ⅟2 • (𝟙 - z X)` is an idempotent on each object `X`, the projection onto the part on which
`z` acts by `-1`, and `𝟙 - 2 • (p X ⊗ p Y ⊗ p Z)` is a twist of the associator of `C`,
`TauCeti.AssociatorTwist.ofInvolution`. It multiplies the associator by `(-1) ^ (a * b * c)`
on the parts of parities `a`, `b`, `c`; the pentagon identity holds because
`(a, b, c) ↦ a * b * c` is a 3-cocycle of `ℤ/2`.

An additive monoidal functor that carries `z` to an involution `z'` is monoidal between the two
twists (`TauCeti.AssociatorTwist.monoidalMapTwistedOfInvolution`).

The twist by `z` is its own inverse: the twist by `z` of the twist by `z` has the monoidal structure
of `C` (`TauCeti.AssociatorTwist.ofInvolution_twistedEnd`,
`TauCeti.AssociatorTwist.ofInvolution_twistedEnd_instMonoidalCategory`).

The endomorphism `𝟙 + (s - 1) • (p X ⊗ p Y)` of `X ⊗ Y`, by which braidings are multiplied, is
`CategoryTheory.NatTrans.oddScale`.

The parts themselves need not exist in `C`: the definition uses only the idempotents.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, §2.3, for `Vec_G^ω`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

universe v v' u u' w

namespace CategoryTheory.NatTrans

open TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] {R : Type w} [CommRing R] [Linear R C]
  [MonoidalCategory C] [Invertible (2 : R)]

/-- The endomorphism `𝟙 + (s - 1) • (p X ⊗ p Y)` of `X ⊗ Y`, where `p = ⅟2 • (𝟙 - z)`. When
`z ≫ z = 𝟙` it is multiplication by `s` on the tensor product of the odd parts of `X` and `Y`, those
on which `z` acts by `-1`, and by `1` on the other parts. -/
def oddScale (z : 𝟭 C ⟶ 𝟭 C) (s : R) (X Y : C) : X ⊗ Y ⟶ X ⊗ Y :=
  𝟙 (X ⊗ Y) + (s - 1) • (oddPart R z X ⊗ₘ oddPart R z Y)

variable {z : 𝟭 C ⟶ 𝟭 C}

theorem oddScale_def (s : R) (X Y : C) :
    oddScale z s X Y = 𝟙 (X ⊗ Y) + (s - 1) • (oddPart R z X ⊗ₘ oddPart R z Y) := (rfl)

@[simp]
theorem oddScale_one (X Y : C) : oddScale z (1 : R) X Y = 𝟙 (X ⊗ Y) := by
  rw [oddScale_def, sub_self, zero_smul, add_zero]

theorem oddScale_comp_oddScale (hz : z ≫ z = 𝟙 _) (s t : R) (X Y : C) :
    oddScale z s X Y ≫ oddScale z t X Y = oddScale z (s * t) X Y := by
  simp only [oddScale_def, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id, tensorHom_comp_tensorHom,
    oddPart_comp_oddPart R hz]
  module

@[reassoc]
theorem tensorHom_comp_oddScale (s : R) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ oddScale z s X' Y' = oddScale z s X Y ≫ (f ⊗ₘ g) := by
  simp only [oddScale_def, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id, tensorHom_comp_tensorHom,
    oddPart_naturality]

/-- On two odd objects `oddScale` is multiplication by the scalar. -/
theorem oddScale_eq_smul_id_of_odd (s : R) {X Y : C} (hX : z.app X = -𝟙 X) (hY : z.app Y = -𝟙 Y) :
    oddScale z s X Y = s • 𝟙 (X ⊗ Y) := by
  rw [oddScale_def, oddPart_eq_id_of_app_eq_neg_id R hX, oddPart_eq_id_of_app_eq_neg_id R hY,
    id_tensorHom_id]
  module

end CategoryTheory.NatTrans

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] {R : Type w} [CommRing R] [Linear R C]

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]
  (R) [Invertible (2 : R)] {z : 𝟭 C ⟶ 𝟭 C} [NatTrans.IsMonoidal z]

/-- The odd part of a tensor product is the sum of the products of parts of opposite parities. -/
theorem oddPart_tensor (X Y : C) :
    oddPart R z (X ⊗ Y) = oddPart R z X ⊗ₘ 𝟙 Y + 𝟙 X ⊗ₘ oddPart R z Y +
      (-2 : R) • (oddPart R z X ⊗ₘ oddPart R z Y) := by
  have h : z.app (X ⊗ Y) = z.app X ⊗ₘ z.app Y := by
    simpa using NatTrans.IsMonoidal.tensor (τ := z) X Y
  have h2 : (⅟2 : R) * 2 = 1 := invOf_mul_self 2
  -- `oddPart_def` with a scalar in place of the subtraction
  have e (W : C) (zW : W ⟶ W) (hW : z.app W = zW) :
      oddPart R z W = (⅟2 : R) • (𝟙 W + (-1 : R) • zW) := by
    rw [oddPart_def, hW, neg_one_smul, ← sub_eq_add_neg]
  simp only [e X _ rfl, e Y _ rfl, e (X ⊗ Y) _ h, smul_tensorHom, tensorHom_smul,
    MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add, smul_add, smul_smul,
    id_tensorHom_id]
  match_scalars
  · linear_combination (⅟2 : R) * h2
  · linear_combination (⅟2 : R) * h2
  · linear_combination (-⅟2 : R) * h2
  · linear_combination (-⅟2 : R) * h2

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- The unit object is even. -/
@[simp]
theorem oddPart_tensorUnit : oddPart R z (𝟙_ C) = 0 :=
  oddPart_eq_zero_of_app_eq_id R <| by simpa using NatTrans.IsMonoidal.unit (τ := z)

/-- The product of the projection onto the odd part of `X ⊗ Y` and the one onto `X` tensor the odd
part of `Y` is the projection onto the even part of `X` tensor the odd part of `Y`. -/
theorem oddPart_tensor_comp_id_tensorHom (hz : z ≫ z = 𝟙 _) (X Y : C) :
    oddPart R z (X ⊗ Y) ≫ (𝟙 X ⊗ₘ oddPart R z Y) =
      (𝟙 X ⊗ₘ oddPart R z Y) - (oddPart R z X ⊗ₘ oddPart R z Y) := by
  simp only [oddPart_tensor, Preadditive.add_comp, Linear.smul_comp, tensorHom_comp_tensorHom,
    oddPart_comp_oddPart R hz, Category.id_comp, Category.comp_id]
  module

/-- A morphism from the unit object to `X ⊗ Y` has no component in the even part of `X` tensor the
odd part of `Y`, since the unit object is even. -/
theorem comp_id_tensorHom_oddPart (hz : z ≫ z = 𝟙 _) {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) :
    f ≫ (𝟙 X ⊗ₘ oddPart R z Y) = f ≫ (oddPart R z X ⊗ₘ oddPart R z Y) := by
  rw [← sub_eq_zero, ← Preadditive.comp_sub, ← oddPart_tensor_comp_id_tensorHom R hz,
    reassoc_of% oddPart_naturality R (z := z) f, oddPart_tensorUnit, Limits.zero_comp]

/-- A morphism from `X ⊗ Y` to the unit object vanishes on the even part of `X` tensor the odd part
of `Y`, since the unit object is even. -/
theorem id_tensorHom_oddPart_comp (hz : z ≫ z = 𝟙 _) {X Y : C} (f : X ⊗ Y ⟶ 𝟙_ C) :
    (𝟙 X ⊗ₘ oddPart R z Y) ≫ f = (oddPart R z X ⊗ₘ oddPart R z Y) ≫ f := by
  rw [← sub_eq_zero, ← Preadditive.sub_comp, ← oddPart_tensor_comp_id_tensorHom R hz,
    ← oddPart_naturality R (z := z) (𝟙 X ⊗ₘ oddPart R z Y), Category.assoc,
    ← oddPart_naturality R (z := z) f, oddPart_tensorUnit, Limits.comp_zero, Limits.comp_zero]

namespace AssociatorTwist

omit [MonoidalPreadditive C] [MonoidalLinear R C] [NatTrans.IsMonoidal z] in
private theorem twist_comp (hz : z ≫ z = 𝟙 _) (X Y Z : C) :
    (𝟙 (X ⊗ Y ⊗ Z) + (-2 : R) • (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z)) ≫
      (𝟙 (X ⊗ Y ⊗ Z) + (-2 : R) • (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z)) =
        𝟙 (X ⊗ Y ⊗ Z) := by
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id, tensorHom_comp_tensorHom, oddPart_comp_oddPart R hz]
  module

/-- The left side of the pentagon for the twisted associator, with the signs moved to the right. -/
private theorem pentagon_left (W X Y Z : C) :
    ((α_ W X Y).hom ≫ (𝟙 _ + (-2 : R) •
        (oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z Y))) ▷ Z ≫
      ((α_ W (X ⊗ Y) Z).hom ≫ (𝟙 _ + (-2 : R) •
        (oddPart R z W ⊗ₘ oddPart R z (X ⊗ Y) ⊗ₘ oddPart R z Z))) ≫
      W ◁ ((α_ X Y Z).hom ≫ (𝟙 _ + (-2 : R) •
        (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z))) =
      ((α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom) ≫
        (𝟙 _ + (-2 : R) • (oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ 𝟙 Z)) ≫
        (𝟙 _ + (-2 : R) • ((oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ 𝟙 Y ⊗ₘ oddPart R z Z) +
          (oddPart R z W ⊗ₘ 𝟙 X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z) +
          (-2 : R) • (oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z))) ≫
        (𝟙 _ + (-2 : R) • (𝟙 W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z)) := by
  have h₁ : (𝟙 _ + (-2 : R) • (oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z Y)) ▷ Z ≫
      (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
      ((α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom) ≫ (𝟙 _ + (-2 : R) •
        (oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ 𝟙 Z)) := by
    simp only [MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
      id_whiskerRight, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul, Quiver.Hom.tensorHom_whiskerRight_comp_associator_hom_comp_whiskerLeft,
      Category.id_comp, Category.comp_id, Category.assoc]
  have h₂ : (𝟙 _ + (-2 : R) •
      (oddPart R z W ⊗ₘ oddPart R z (X ⊗ Y) ⊗ₘ oddPart R z Z)) ≫ W ◁ (α_ X Y Z).hom =
      W ◁ (α_ X Y Z).hom ≫ (𝟙 _ + (-2 : R) •
        ((oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ 𝟙 Y ⊗ₘ oddPart R z Z) +
        (oddPart R z W ⊗ₘ 𝟙 X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z) +
        (-2 : R) •
          (oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z))) := by
    simp only [oddPart_tensor, MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add,
      smul_tensorHom, tensorHom_smul, Preadditive.add_comp, Preadditive.comp_add,
      Linear.smul_comp, Linear.comp_smul, Quiver.Hom.tensorHom_comp_whiskerLeft_associator_hom,
      Category.id_comp, Category.comp_id]
  have h₃ : W ◁ (𝟙 _ + (-2 : R) • (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z)) =
      𝟙 _ + (-2 : R) • (𝟙 W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z) := by
    rw [MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
      id_tensorHom]
  rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, h₃]
  simp only [Category.assoc] at h₁ ⊢
  rw [reassoc_of% h₂, reassoc_of% h₁]

/-- The right side of the pentagon for the twisted associator, with the signs moved to the right. -/
private theorem pentagon_right (W X Y Z : C) :
    ((α_ (W ⊗ X) Y Z).hom ≫ (𝟙 _ + (-2 : R) •
        (oddPart R z (W ⊗ X) ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z))) ≫
      (α_ W X (Y ⊗ Z)).hom ≫ (𝟙 _ + (-2 : R) •
        (oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z (Y ⊗ Z))) =
      ((α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom) ≫
        (𝟙 _ + (-2 : R) • ((oddPart R z W ⊗ₘ 𝟙 X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z) +
          (𝟙 W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z) +
          (-2 : R) • (oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z))) ≫
        (𝟙 _ + (-2 : R) • ((oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ 𝟙 Z) +
          (oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ 𝟙 Y ⊗ₘ oddPart R z Z) +
          (-2 : R) •
            (oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z))) := by
  have h₁ : (𝟙 _ + (-2 : R) •
      (oddPart R z (W ⊗ X) ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z)) ≫ (α_ W X (Y ⊗ Z)).hom =
      (α_ W X (Y ⊗ Z)).hom ≫ (𝟙 _ + (-2 : R) •
        ((oddPart R z W ⊗ₘ 𝟙 X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z) +
        (𝟙 W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z) +
        (-2 : R) •
          (oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z))) := by
    simp only [oddPart_tensor, MonoidalPreadditive.add_tensor, smul_tensorHom,
      Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      associator_naturality, Category.id_comp, Category.comp_id]
  have h₂ : oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z (Y ⊗ Z) =
      (oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ 𝟙 Z) +
        (oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ 𝟙 Y ⊗ₘ oddPart R z Z) +
        (-2 : R) • (oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z) := by
    simp only [oddPart_tensor, MonoidalPreadditive.tensor_add, tensorHom_smul]
  rw [h₂]
  simp only [Category.assoc]
  rw [reassoc_of% h₁]

variable (z) in
/-- **The twist of a linear monoidal category by a monoidal involution** `z` of its identity
functor, when `2` is invertible: the associator is multiplied by `𝟙 - 2 • (p X ⊗ p Y ⊗ p Z)`, where
`p = ⅟2 • (𝟙 - z)`. This is the sign `(-1) ^ (a * b * c)` on the parts of parities `a`, `b`,
`c`. -/
def ofInvolution (hz : z ≫ z = 𝟙 _) : AssociatorTwist C where
  app X Y Z :=
    { hom := 𝟙 _ + (-2 : R) • (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z)
      inv := 𝟙 _ + (-2 : R) • (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z)
      hom_inv_id := by exact twist_comp R hz X Y Z
      inv_hom_id := by exact twist_comp R hz X Y Z }
  naturality f g h := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id, tensorHom_comp_tensorHom, oddPart_naturality]
  pentagon W X Y Z := by
    refine (pentagon_left R W X Y Z).trans (Eq.trans ?_ (pentagon_right R W X Y Z).symm)
    rw [MonoidalCategory.pentagon]
    congr 1
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id, tensorHom_comp_tensorHom, oddPart_comp_oddPart R hz,
      smul_add, smul_smul]
    module
  app_unit X Y := by
    have h : oddPart R z X ⊗ₘ oddPart R z (𝟙_ C) ⊗ₘ oddPart R z Y = 0 := by
      rw [oddPart_tensorUnit, MonoidalPreadditive.zero_tensor, MonoidalPreadditive.tensor_zero]
    simp only [h, smul_zero, add_zero]

@[simp]
theorem ofInvolution_app_hom (hz : z ≫ z = 𝟙 _) (X Y Z : C) :
    ((ofInvolution R z hz).app X Y Z).hom =
      𝟙 _ + (-2 : R) • (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z) := (rfl)

@[simp]
theorem ofInvolution_app_inv (hz : z ≫ z = 𝟙 _) (X Y Z : C) :
    ((ofInvolution R z hz).app X Y Z).inv =
      𝟙 _ + (-2 : R) • (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z) := (rfl)

/-- On three odd objects the twist is `-1`. -/
theorem ofInvolution_app_hom_eq_neg_id_of_odd (hz : z ≫ z = 𝟙 _) {X Y Z : C} (hX : z.app X = -𝟙 X)
    (hY : z.app Y = -𝟙 Y) (hZ : z.app Z = -𝟙 Z) :
    ((ofInvolution R z hz).app X Y Z).hom = -𝟙 _ := by
  rw [ofInvolution_app_hom, oddPart_eq_id_of_app_eq_neg_id R hX,
    oddPart_eq_id_of_app_eq_neg_id R hY, oddPart_eq_id_of_app_eq_neg_id R hZ, id_tensorHom_id,
    id_tensorHom_id]
  module

section Map

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear R D] {z' : 𝟭 D ⟶ 𝟭 D} [NatTrans.IsMonoidal z']

/-- An additive lax monoidal functor that carries `z` to `z'` carries the twist by `z` to the twist
by `z'`. -/
theorem ofInvolution_app_hom_comp_μ (hz : z ≫ z = 𝟙 _) (hz' : z' ≫ z' = 𝟙 _) (F : C ⥤ D)
    [F.LaxMonoidal] [F.Additive] (h : ∀ X : C, F.map (z.app X) = z'.app (F.obj X))
    (X Y Z : C) :
    ((ofInvolution R z' hz').app (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        F.obj X ◁ Functor.LaxMonoidal.μ F Y Z ≫ Functor.LaxMonoidal.μ F X (Y ⊗ Z) =
      F.obj X ◁ Functor.LaxMonoidal.μ F Y Z ≫ Functor.LaxMonoidal.μ F X (Y ⊗ Z) ≫
        F.map ((ofInvolution R z hz).app X Y Z).hom := by
  have e : F.map ((ofInvolution R z hz).app X Y Z).hom =
      𝟙 _ + (-2 : R) • F.map (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z) := by
    have h2 := map_intCast_smul F.mapAddHom R R (-2)
      (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z)
    rw [F.coe_mapAddHom] at h2
    push_cast at h2
    rw [ofInvolution_app_hom, F.map_add, h2, F.map_id]
  rw [e, ofInvolution_app_hom, ← map_oddPart R F (h X), ← map_oddPart R F (h Y),
    ← map_oddPart R F (h Z)]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id,
    Functor.LaxMonoidal.tensorHom_comp_whiskerLeft_μ_comp_μ]

/-- **An additive monoidal functor that carries `z` to `z'` is monoidal between the twists** by
these involutions, with the same structure morphisms: see `monoidalMapTwistedOfInvolution_ε` and
`monoidalMapTwistedOfInvolution_μ`, and `monoidalMapTwistedOfInvolution_η` and
`monoidalMapTwistedOfInvolution_δ` for their inverses. -/
@[implicit_reducible]
def monoidalMapTwistedOfInvolution (hz : z ≫ z = 𝟙 _) (hz' : z' ≫ z' = 𝟙 _) (F : C ⥤ D)
    [F.Monoidal] [F.Additive] (h : ∀ X : C, F.map (z.app X) = z'.app (F.obj X)) :
    (mapTwisted (ofInvolution R z hz) (ofInvolution R z' hz') F).Monoidal :=
  F.monoidalMapTwisted (ofInvolution_app_hom_comp_μ R hz hz' F h)

/-- The unit comparison of the functor between the twists is that of `F`. -/
theorem monoidalMapTwistedOfInvolution_ε (hz : z ≫ z = 𝟙 _) (hz' : z' ≫ z' = 𝟙 _) (F : C ⥤ D)
    [F.Monoidal] [F.Additive] (h : ∀ X : C, F.map (z.app X) = z'.app (F.obj X)) :
    letI := monoidalMapTwistedOfInvolution R hz hz' F h
    Functor.LaxMonoidal.ε (mapTwisted (ofInvolution R z hz) (ofInvolution R z' hz') F) =
      Functor.LaxMonoidal.ε F :=
  F.monoidalMapTwisted_ε (ofInvolution_app_hom_comp_μ R hz hz' F h)

/-- The tensor comparison of the functor between the twists is that of `F`. -/
theorem monoidalMapTwistedOfInvolution_μ (hz : z ≫ z = 𝟙 _) (hz' : z' ≫ z' = 𝟙 _) (F : C ⥤ D)
    [F.Monoidal] [F.Additive] (h : ∀ X : C, F.map (z.app X) = z'.app (F.obj X)) (X Y : C) :
    letI := monoidalMapTwistedOfInvolution R hz hz' F h
    Functor.LaxMonoidal.μ (mapTwisted (ofInvolution R z hz) (ofInvolution R z' hz') F) X Y =
      Functor.LaxMonoidal.μ F X Y :=
  F.monoidalMapTwisted_μ (ofInvolution_app_hom_comp_μ R hz hz' F h) X Y

/-- The inverse unit comparison of the functor between the twists is that of `F`. -/
theorem monoidalMapTwistedOfInvolution_η (hz : z ≫ z = 𝟙 _) (hz' : z' ≫ z' = 𝟙 _) (F : C ⥤ D)
    [F.Monoidal] [F.Additive] (h : ∀ X : C, F.map (z.app X) = z'.app (F.obj X)) :
    letI := monoidalMapTwistedOfInvolution R hz hz' F h
    Functor.OplaxMonoidal.η (mapTwisted (ofInvolution R z hz) (ofInvolution R z' hz') F) =
      Functor.OplaxMonoidal.η F :=
  F.monoidalMapTwisted_η (ofInvolution_app_hom_comp_μ R hz hz' F h)

/-- The inverse tensor comparison of the functor between the twists is that of `F`. -/
theorem monoidalMapTwistedOfInvolution_δ (hz : z ≫ z = 𝟙 _) (hz' : z' ≫ z' = 𝟙 _) (F : C ⥤ D)
    [F.Monoidal] [F.Additive] (h : ∀ X : C, F.map (z.app X) = z'.app (F.obj X)) (X Y : C) :
    letI := monoidalMapTwistedOfInvolution R hz hz' F h
    Functor.OplaxMonoidal.δ (mapTwisted (ofInvolution R z hz) (ofInvolution R z' hz') F) X Y =
      Functor.OplaxMonoidal.δ F X Y :=
  F.monoidalMapTwisted_δ (ofInvolution_app_hom_comp_μ R hz hz' F h) X Y

end Map

/-! ### Twisting twice by an involution -/

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- The odd part of an object for `z` is the same in the twisted category. -/
@[simp]
theorem oddPart_twistedEnd (w : AssociatorTwist C) (z : 𝟭 C ⟶ 𝟭 C) (X : w.Twisted) :
    oddPart R (w.twistedEnd z) X = w.toTwisted.map (oddPart R z (w.ofTwisted.obj X)) :=
  (map_oddPart R w.toTwisted (z := z) (z' := w.twistedEnd z) (X := w.ofTwisted.obj X)
    (w.twistedEnd_app z X).symm).symm

/-- **The twist by an involution is its own inverse**: on the twist of `C` by `z`, the twist by `z`
is the inverse twist. -/
theorem ofInvolution_twistedEnd (hz : z ≫ z = 𝟙 _) :
    ofInvolution R ((ofInvolution R z hz).twistedEnd z)
        ((ofInvolution R z hz).twistedEnd_comp_self hz) = (ofInvolution R z hz).inverse := by
  refine AssociatorTwist.ext fun X Y Z ↦ ?_
  rw [ofInvolution_app_hom, inverse_app_hom, ofInvolution_app_inv, oddPart_twistedEnd,
    oddPart_twistedEnd, oddPart_twistedEnd]
  -- The tensor product and the linear structure of the twisted category are those of `C`.
  rfl

/-- **Twisting twice by an involution gives back `C`**: the monoidal structures are equal, on the
same category. -/
theorem ofInvolution_twistedEnd_instMonoidalCategory (hz : z ≫ z = 𝟙 _) :
    ((ofInvolution R ((ofInvolution R z hz).twistedEnd z)
      ((ofInvolution R z hz).twistedEnd_comp_self hz)).instMonoidalCategory : MonoidalCategory C) =
        ‹MonoidalCategory C› := by
  rw [ofInvolution_twistedEnd]
  exact inverse_instMonoidalCategory _

end AssociatorTwist

end TauCeti
