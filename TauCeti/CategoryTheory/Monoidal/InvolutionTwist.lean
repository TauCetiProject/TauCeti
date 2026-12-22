/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Monoidal.AssociatorTwist
public import TauCeti.CategoryTheory.Monoidal.Linear
public import TauCeti.RingTheory.Idempotents.SquareRootOne
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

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

The parts themselves need not exist in `C`: the definition uses only the idempotents.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, §2.3, for `Vec_G^ω`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

universe v v' u u' w

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] {R : Type w} [CommRing R] [Linear R C]

section OddPart

variable (R) [Invertible (2 : R)] (z : 𝟭 C ⟶ 𝟭 C)

/-- The endomorphism `⅟2 • (𝟙 X - z.app X)` of `X`, the component at `X` of `⅟2 • (𝟙 - z)`; it is
natural in `X` (`oddPart_naturality`). When `z ≫ z = 𝟙` it is idempotent and projects `X` onto the
part on which `z` acts by `-1`. It is `TauCeti.halfOneAdd` in the endomorphism algebra of `X`. -/
def oddPart (X : C) : X ⟶ X :=
  (halfOneAdd R (-End.of (z.app X)) : End X).asHom

theorem oddPart_def (X : C) :
    letI zX : X ⟶ X := z.app X
    oddPart R z X = (⅟2 : R) • (𝟙 X - zX) := by
  rw [oddPart, halfOneAdd_def, End.smul_asHom, End.add_asHom, End.neg_asHom, End.one_asHom,
    ← sub_eq_add_neg]

/-- `oddPart_def` with a scalar in place of the subtraction, for computations with scalars. -/
private theorem oddPart_eq (X : C) :
    letI zX : X ⟶ X := z.app X
    oddPart R z X = (⅟2 : R) • (𝟙 X + (-1 : R) • zX) := by
  rw [oddPart_def, neg_one_smul, ← sub_eq_add_neg]

variable {z}

@[reassoc]
theorem oddPart_naturality {X Y : C} (f : X ⟶ Y) : f ≫ oddPart R z Y = oddPart R z X ≫ f := by
  have h : f ≫ (z.app Y : Y ⟶ Y) = (z.app X : X ⟶ X) ≫ f := z.naturality f
  simp only [oddPart_eq, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_add,
    Preadditive.add_comp, Category.comp_id, Category.id_comp, h]

theorem oddPart_comp_oddPart (hz : z ≫ z = 𝟙 _) (X : C) :
    oddPart R z X ≫ oddPart R z X = oddPart R z X := by
  have h : (End.of (z.app X) : End X) * (End.of (z.app X) : End X) = 1 :=
    End.ext (congrArg (fun t : 𝟭 C ⟶ 𝟭 C => t.app X) hz)
  exact congrArg End.asHom (isIdempotentElem_halfOneAdd_neg R h)

private theorem smul_comp_self {X : C} {t : X ⟶ X} (h : t ≫ t = 𝟙 X) :
    ((⅟2 : R) • (𝟙 X + (-1 : R) • t)) ≫ t = -((⅟2 : R) • (𝟙 X + (-1 : R) • t)) := by
  simp only [Linear.smul_comp, Preadditive.add_comp, Category.id_comp, h]
  module

/-- `z` acts by `-1` on the odd part. -/
@[reassoc]
theorem oddPart_comp_app (hz : z ≫ z = 𝟙 _) (X : C) :
    oddPart R z X ≫ (z.app X : X ⟶ X) = -oddPart R z X := by
  rw [oddPart_eq]
  exact smul_comp_self R (congrArg (fun t : 𝟭 C ⟶ 𝟭 C => t.app X) hz)

/-- `z` acts by `-1` on the odd part. -/
@[reassoc]
theorem app_comp_oddPart (hz : z ≫ z = 𝟙 _) (X : C) :
    (z.app X : X ⟶ X) ≫ oddPart R z X = -oddPart R z X :=
  (oddPart_naturality R (z.app X : X ⟶ X)).trans (oddPart_comp_app R hz X)

/-- On an object on which `z` acts by `-1`, the odd part is everything. -/
theorem oddPart_eq_id_of_app_eq_neg_id {X : C} (h : z.app X = -𝟙 X) : oddPart R z X = 𝟙 X := by
  have h2 : (⅟2 : R) * 2 = 1 := invOf_mul_self 2
  rw [oddPart_eq, h]
  match_scalars
  linear_combination h2

/-- On an object on which `z` acts by `1`, the odd part is zero. -/
theorem oddPart_eq_zero_of_app_eq_id {X : C} (h : z.app X = 𝟙 X) : oddPart R z X = 0 := by
  rw [oddPart_eq, h]
  module

section Map

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] (F : C ⥤ D) [F.Additive]

/-- An additive functor commutes with multiplication by `⅟2`, because `⅟2 • f + ⅟2 • f = f`. -/
private theorem map_invOf_two_smul {X Y : C} (f : X ⟶ Y) :
    F.map ((⅟2 : R) • f) = (⅟2 : R) • F.map f := by
  have h : F.map ((⅟2 : R) • f) + F.map ((⅟2 : R) • f) = F.map f := by
    rw [← F.map_add, ← add_smul, invOf_two_add_invOf_two, one_smul]
  rw [← h, smul_add, ← add_smul, invOf_two_add_invOf_two, one_smul]

omit [Invertible (2 : R)] in
private theorem map_neg_two_smul {X Y : C} (f : X ⟶ Y) :
    F.map ((-2 : R) • f) = (-2 : R) • F.map f := by
  have h : (-2 : R) • f = -(f + f) := by module
  rw [h, F.map_neg, F.map_add]
  module

/-- An additive functor that carries `z` to `z'` carries the odd part for `z` to that for `z'`. -/
theorem map_oddPart {z' : 𝟭 D ⟶ 𝟭 D} {X : C} (h : F.map (z.app X) = z'.app (F.obj X)) :
    F.map (oddPart R z X) = oddPart R z' (F.obj X) := by
  rw [oddPart_def, oddPart_def, map_invOf_two_smul, ← h, F.map_sub, F.map_id]

end Map

end OddPart

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]

variable (R) [Invertible (2 : R)] {z : 𝟭 C ⟶ 𝟭 C} [NatTrans.IsMonoidal z]

/-- The odd part of a tensor product is the sum of the products of parts of opposite parities. -/
theorem oddPart_tensor (X Y : C) :
    oddPart R z (X ⊗ Y) = oddPart R z X ⊗ₘ 𝟙 Y + 𝟙 X ⊗ₘ oddPart R z Y +
      (-2 : R) • (oddPart R z X ⊗ₘ oddPart R z Y) := by
  have h : z.app (X ⊗ Y) = z.app X ⊗ₘ z.app Y := by
    simpa using NatTrans.IsMonoidal.tensor (τ := z) X Y
  have h2 : (⅟2 : R) * 2 = 1 := invOf_mul_self 2
  simp only [oddPart_eq, h, smul_tensorHom, tensorHom_smul, MonoidalPreadditive.add_tensor,
    MonoidalPreadditive.tensor_add, smul_add, smul_smul, id_tensorHom_id]
  match_scalars
  · linear_combination (⅟2 : R) * h2
  · linear_combination (⅟2 : R) * h2
  · linear_combination (-⅟2 : R) * h2
  · linear_combination (-⅟2 : R) * h2

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- The unit object is even. -/
theorem oddPart_tensorUnit : oddPart R z (𝟙_ C) = 0 :=
  oddPart_eq_zero_of_app_eq_id R <| by simpa using NatTrans.IsMonoidal.unit (τ := z)

namespace AssociatorTwist

omit [MonoidalPreadditive C] [MonoidalLinear R C] [NatTrans.IsMonoidal z] in
private theorem twist_comp (hz : z ≫ z = 𝟙 _) (X Y Z : C) :
    (𝟙 (X ⊗ Y ⊗ Z) + (-2 : R) • (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z)) ≫
      (𝟙 (X ⊗ Y ⊗ Z) + (-2 : R) • (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z)) =
        𝟙 (X ⊗ Y ⊗ Z) := by
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id, tensorHom_comp_tensorHom, oddPart_comp_oddPart R hz]
  module

omit [Preadditive C] [MonoidalPreadditive C] in
private theorem move₁ {W X Y : C} (Z : C) (f : W ⟶ W) (g : X ⟶ X) (h : Y ⟶ Y) :
    (f ⊗ₘ g ⊗ₘ h) ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
      ((α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom) ≫ (f ⊗ₘ g ⊗ₘ h ⊗ₘ 𝟙 Z) := by
  simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, associator_naturality,
    associator_naturality_assoc, Category.assoc, Category.comp_id, Category.id_comp]

omit [Preadditive C] [MonoidalPreadditive C] in
private theorem move₂ {W X Y Z : C} (f : W ⟶ W) (g : X ⟶ X) (h : Y ⟶ Y) (k : Z ⟶ Z) :
    (f ⊗ₘ (g ⊗ₘ h) ⊗ₘ k) ≫ W ◁ (α_ X Y Z).hom =
      W ◁ (α_ X Y Z).hom ≫ (f ⊗ₘ g ⊗ₘ h ⊗ₘ k) := by
  simp only [← id_tensorHom, tensorHom_comp_tensorHom, associator_naturality, Category.comp_id,
    Category.id_comp]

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
      Linear.comp_smul, move₁, Category.id_comp, Category.comp_id]
  have h₂ : (𝟙 _ + (-2 : R) •
      (oddPart R z W ⊗ₘ oddPart R z (X ⊗ Y) ⊗ₘ oddPart R z Z)) ≫ W ◁ (α_ X Y Z).hom =
      W ◁ (α_ X Y Z).hom ≫ (𝟙 _ + (-2 : R) •
        ((oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ 𝟙 Y ⊗ₘ oddPart R z Z) +
        (oddPart R z W ⊗ₘ 𝟙 X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z) +
        (-2 : R) •
          (oddPart R z W ⊗ₘ oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z))) := by
    simp only [oddPart_tensor, MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add,
      smul_tensorHom, tensorHom_smul, Preadditive.add_comp, Preadditive.comp_add,
      Linear.smul_comp, Linear.comp_smul, move₂, Category.id_comp, Category.comp_id]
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
@[expose]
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

omit [Preadditive C] [MonoidalPreadditive C] [Preadditive D] [MonoidalPreadditive D] in
open Functor.LaxMonoidal in
private theorem map_μ_μ (F : C ⥤ D) [F.Monoidal] {X Y Z : C} (f : X ⟶ X) (g : Y ⟶ Y)
    (h : Z ⟶ Z) :
    (F.map f ⊗ₘ F.map g ⊗ₘ F.map h) ≫ F.obj X ◁ μ F Y Z ≫ μ F X (Y ⊗ Z) =
      F.obj X ◁ μ F Y Z ≫ μ F X (Y ⊗ Z) ≫ F.map (f ⊗ₘ g ⊗ₘ h) := by
  rw [← μ_natural, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    μ_natural, Category.comp_id, Category.id_comp]

/-- An additive monoidal functor that carries `z` to `z'` carries the twist by `z` to the twist by
`z'`. -/
theorem ofInvolution_app_hom_comp_μ (hz : z ≫ z = 𝟙 _) (hz' : z' ≫ z' = 𝟙 _) (F : C ⥤ D)
    [F.Monoidal] [F.Additive] (h : ∀ X : C, F.map (z.app X) = z'.app (F.obj X))
    (X Y Z : C) :
    ((ofInvolution R z' hz').app (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        F.obj X ◁ Functor.LaxMonoidal.μ F Y Z ≫ Functor.LaxMonoidal.μ F X (Y ⊗ Z) =
      F.obj X ◁ Functor.LaxMonoidal.μ F Y Z ≫ Functor.LaxMonoidal.μ F X (Y ⊗ Z) ≫
        F.map ((ofInvolution R z hz).app X Y Z).hom := by
  have e : F.map ((ofInvolution R z hz).app X Y Z).hom =
      𝟙 _ + (-2 : R) • F.map (oddPart R z X ⊗ₘ oddPart R z Y ⊗ₘ oddPart R z Z) := by
    rw [ofInvolution_app_hom, F.map_add, map_neg_two_smul, F.map_id]
  rw [e, ofInvolution_app_hom, ← map_oddPart R F (h X), ← map_oddPart R F (h Y),
    ← map_oddPart R F (h Z)]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id, map_μ_μ]

/-- **An additive monoidal functor that carries `z` to `z'` is monoidal between the twists** by
these involutions, with the same structure morphisms. -/
@[implicit_reducible]
def monoidalMapTwistedOfInvolution (hz : z ≫ z = 𝟙 _) (hz' : z' ≫ z' = 𝟙 _) (F : C ⥤ D)
    [F.Monoidal] [F.Additive] (h : ∀ X : C, F.map (z.app X) = z'.app (F.obj X)) :
    (mapTwisted (ofInvolution R z hz) (ofInvolution R z' hz') F).Monoidal :=
  monoidalMapTwisted F (ofInvolution_app_hom_comp_μ R hz hz' F h)

section

variable (hz : z ≫ z = 𝟙 _) (hz' : z' ≫ z' = 𝟙 _) (F : C ⥤ D) [F.Monoidal] [F.Additive]
  (h : ∀ X : C, F.map (z.app X) = z'.app (F.obj X))

/-- The unit comparison of `monoidalMapTwistedOfInvolution` is that of `F`. -/
theorem monoidalMapTwistedOfInvolution_ε :
    letI := monoidalMapTwistedOfInvolution R hz hz' F h
    Functor.LaxMonoidal.ε (mapTwisted (ofInvolution R z hz) (ofInvolution R z' hz') F) =
      Functor.LaxMonoidal.ε F :=
  monoidalMapTwisted_ε F (ofInvolution_app_hom_comp_μ R hz hz' F h)

/-- The tensor comparison of `monoidalMapTwistedOfInvolution` is that of `F`. -/
theorem monoidalMapTwistedOfInvolution_μ (X Y : C) :
    letI := monoidalMapTwistedOfInvolution R hz hz' F h
    Functor.LaxMonoidal.μ (mapTwisted (ofInvolution R z hz) (ofInvolution R z' hz') F) X Y =
      Functor.LaxMonoidal.μ F X Y :=
  monoidalMapTwisted_μ F (ofInvolution_app_hom_comp_μ R hz hz' F h) X Y

/-- The inverse unit comparison of `monoidalMapTwistedOfInvolution` is that of `F`. -/
theorem monoidalMapTwistedOfInvolution_η :
    letI := monoidalMapTwistedOfInvolution R hz hz' F h
    Functor.OplaxMonoidal.η (mapTwisted (ofInvolution R z hz) (ofInvolution R z' hz') F) =
      Functor.OplaxMonoidal.η F :=
  monoidalMapTwisted_η F (ofInvolution_app_hom_comp_μ R hz hz' F h)

/-- The inverse tensor comparison of `monoidalMapTwistedOfInvolution` is that of `F`. -/
theorem monoidalMapTwistedOfInvolution_δ (X Y : C) :
    letI := monoidalMapTwistedOfInvolution R hz hz' F h
    Functor.OplaxMonoidal.δ (mapTwisted (ofInvolution R z hz) (ofInvolution R z' hz') F) X Y =
      Functor.OplaxMonoidal.δ F X Y :=
  monoidalMapTwisted_δ F (ofInvolution_app_hom_comp_μ R hz hz' F h) X Y

end

end Map

end AssociatorTwist

end TauCeti
