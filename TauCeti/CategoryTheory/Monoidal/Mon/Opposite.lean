/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
import TauCeti.CategoryTheory.Monoidal.Braided.TensorMu

/-!
# The opposite of a monoid object

In a braided monoidal category the opposite of a monoid object `A` is the same object with the same
unit and with multiplication `β ≫ μ`, the original multiplication after the braiding. For modules
over a commutative ring it is the opposite algebra `Aᵐᵒᵖ`. This is a different construction from
Mathlib's `CategoryTheory.mopMonObj`, which keeps the multiplication and reverses the tensor product
of the category.

## Main declarations

* `CategoryTheory.Mon.opposite`: the opposite monoid object.
* `CategoryTheory.Mon.oppositeFunctor`: it is functorial.
* `CategoryTheory.Mon.oppositeOppositeIso`: in a symmetric category, taking opposites is an
  involution.
* `CategoryTheory.Mon.oppositeTensorIso`: in a symmetric category, the opposite of a tensor product
  is the tensor product of the opposites.
* `CategoryTheory.Functor.mapMonOppositeIso`: braided functors commute with opposites.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory
open scoped MonObj

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Mon

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- The opposite of a monoid object in a braided category: the same object and unit, with the
multiplication precomposed with the braiding.

It is `implicit_reducible` so that the carrier of `A.opposite` is recognized as `A.X` in composites
of morphisms of `C`. -/
@[expose, implicit_reducible, simps X]
def opposite (A : Mon C) : Mon C where
  X := A.X
  mon :=
    { one := η[A.X]
      mul := (β_ A.X A.X).hom ≫ μ[A.X]
      one_mul := by simp
      mul_one := by simp
      mul_assoc := by
        have h := congrArg (fun t ↦ (α_ A.X A.X A.X).hom ≫ t ≫ A.X ◁ μ[A.X] ≫ μ[A.X])
          (yang_baxter A.X A.X A.X)
        simp only [Category.assoc, Iso.hom_inv_id_assoc] at h
        simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp,
          braiding_naturality_left_assoc, braiding_naturality_right_assoc,
          braiding_tensor_left_hom, braiding_tensor_right_hom, MonObj.mul_assoc,
          Iso.inv_hom_id_assoc, h] }

/-- The unit of the opposite monoid object is the original one. -/
@[simp]
lemma opposite_one (A : Mon C) : η[A.opposite.X] = η[A.X] := rfl

/-- The multiplication of the opposite monoid object is the original one after the braiding. -/
@[simp]
lemma opposite_mul (A : Mon C) : μ[A.opposite.X] = (β_ A.X A.X).hom ≫ μ[A.X] := rfl

-- The body is exposed because `oppositeFunctor_map_hom` compares morphisms with the carriers of
-- `oppositeFunctor.obj A` and of `A`, so its statement needs `oppositeFunctor.obj` to unfold.
/-- The opposite of monoid objects is functorial, with the same underlying morphisms. -/
@[expose, simps! obj map_hom]
def oppositeFunctor : Mon C ⥤ Mon C where
  obj := opposite
  map {A B} f :=
    { hom := f.hom
      isMonHom_hom :=
        { one_hom := IsMonHom.one_hom f.hom
          mul_hom := by simp } }

section Symmetric

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

/-- In a symmetric monoidal category the opposite of the opposite of a monoid object is the original
monoid object, by the identity of the underlying object. -/
def oppositeOppositeIso (A : Mon C) : A.opposite.opposite ≅ A :=
  mkIso (Iso.refl A.X) (Category.comp_id _) <| by
    rw [opposite_mul, opposite_mul]
    dsimp only [opposite_X, Iso.refl_hom]
    simp

@[simp]
theorem oppositeOppositeIso_hom_hom (A : Mon C) : (oppositeOppositeIso A).hom.hom = 𝟙 A.X :=
  (rfl)

@[simp]
theorem oppositeOppositeIso_inv_hom (A : Mon C) : (oppositeOppositeIso A).inv.hom = 𝟙 A.X :=
  (rfl)

/-- In a symmetric monoidal category the opposite of a tensor product of monoid objects is the
tensor product of the opposites, by the identity of the underlying object. -/
def oppositeTensorIso (A B : Mon C) : (A ⊗ B).opposite ≅ A.opposite ⊗ B.opposite :=
  mkIso (Iso.refl (A.X ⊗ B.X)) (Category.comp_id _) <| by
    rw [opposite_mul, tensorObj_mul, tensorObj_mul, opposite_mul, opposite_mul]
    dsimp only [opposite_X, Iso.refl_hom, monMonoidalStruct_tensorObj_X]
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp, ← tensorHom_comp_tensorHom,
      TauCeti.braiding_comp_tensorμ_assoc]

@[simp]
theorem oppositeTensorIso_hom_hom (A B : Mon C) :
    (oppositeTensorIso A B).hom.hom = 𝟙 (A.X ⊗ B.X) :=
  (rfl)

@[simp]
theorem oppositeTensorIso_inv_hom (A B : Mon C) :
    (oppositeTensorIso A B).inv.hom = 𝟙 (A.X ⊗ B.X) :=
  (rfl)

end Symmetric

end CategoryTheory.Mon

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

-- `Functor.obj.μ_def` applies to `F.mapMon.obj A` once its carrier is seen as `F.obj A.X`.
attribute [local implicit_reducible] mapMon in
/-- Braided functors commute with passing to the opposite monoid object. -/
def mapMonOppositeIso (F : C ⥤ D) [F.LaxBraided] (A : Mon C) :
    F.mapMon.obj A.opposite ≅ (F.mapMon.obj A).opposite :=
  Mon.mkIso (Iso.refl (F.obj A.X)) (Category.comp_id _) <| by
    rw [Mon.opposite_mul, obj.μ_def, obj.μ_def, Mon.opposite_mul]
    dsimp only [mapMon, Mon.opposite_X, Iso.refl_hom]
    simp [LaxBraided.braided_assoc]

@[simp]
theorem mapMonOppositeIso_hom_hom (F : C ⥤ D) [F.LaxBraided] (A : Mon C) :
    (F.mapMonOppositeIso A).hom.hom = 𝟙 (F.obj A.X) :=
  (rfl)

@[simp]
theorem mapMonOppositeIso_inv_hom (F : C ⥤ D) [F.LaxBraided] (A : Mon C) :
    (F.mapMonOppositeIso A).inv.hom = 𝟙 (F.obj A.X) :=
  (rfl)

end CategoryTheory.Functor
