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
multiplication precomposed with the braiding. -/
@[expose, simps X mon_one mon_mul]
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

/-- The opposite of monoid objects is functorial, with the same underlying morphisms. -/
@[expose, simps! obj map_hom]
def oppositeFunctor : Mon C ⥤ Mon C where
  obj := opposite
  map {A B} f :=
    { hom := f.hom
      isMonHom_hom :=
        { one_hom := IsMonHom.one_hom f.hom
          mul_hom := by
            -- `simp` does not see `f.hom` as a morphism between the carriers of the opposites.
            change ((β_ A.X A.X).hom ≫ μ[A.X]) ≫ f.hom =
              (f.hom ⊗ₘ f.hom) ≫ (β_ B.X B.X).hom ≫ μ[B.X]
            rw [Category.assoc, IsMonHom.mul_hom, braiding_naturality_assoc] } }

section Symmetric

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

/-- In a symmetric monoidal category the opposite of the opposite of a monoid object is the original
monoid object, by the identity of the underlying object. -/
@[expose, simps! hom_hom inv_hom]
def oppositeOppositeIso (A : Mon C) : A.opposite.opposite ≅ A :=
  mkIso (Iso.refl A.X) (Category.comp_id _) <| by
    -- The multiplication of `A.opposite.opposite` is `β ≫ β ≫ μ` by definition.
    change ((β_ A.X A.X).hom ≫ (β_ A.X A.X).hom ≫ μ[A.X]) ≫ 𝟙 A.X =
      (𝟙 A.X ⊗ₘ 𝟙 A.X) ≫ μ[A.X]
    rw [SymmetricCategory.symmetry_assoc, id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- In a symmetric monoidal category the opposite of a tensor product of monoid objects is the
tensor product of the opposites, by the identity of the underlying object. -/
@[expose, simps! hom_hom inv_hom]
def oppositeTensorIso (A B : Mon C) : (A ⊗ B).opposite ≅ A.opposite ⊗ B.opposite :=
  mkIso (Iso.refl (A.X ⊗ B.X)) (Category.comp_id _) <| by
    -- The multiplication of a tensor product of monoid objects is `tensorμ ≫ (μ ⊗ₘ μ)`, and that of
    -- an opposite is `β ≫ μ`, by definition.
    change ((β_ (A.X ⊗ B.X) (A.X ⊗ B.X)).hom ≫ tensorμ A.X B.X A.X B.X ≫ (μ[A.X] ⊗ₘ μ[B.X])) ≫
        𝟙 (A.X ⊗ B.X) =
      (𝟙 (A.X ⊗ B.X) ⊗ₘ 𝟙 (A.X ⊗ B.X)) ≫ tensorμ A.X B.X A.X B.X ≫
        (((β_ A.X A.X).hom ≫ μ[A.X]) ⊗ₘ ((β_ B.X B.X).hom ≫ μ[B.X]))
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp, ← tensorHom_comp_tensorHom,
      TauCeti.braiding_comp_tensorμ_assoc]

end Symmetric

end CategoryTheory.Mon

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- Braided functors commute with passing to the opposite monoid object. -/
@[expose, simps! hom_hom inv_hom]
def mapMonOppositeIso (F : C ⥤ D) [F.LaxBraided] (A : Mon C) :
    F.mapMon.obj A.opposite ≅ (F.mapMon.obj A).opposite :=
  Mon.mkIso (Iso.refl (F.obj A.X)) (Category.comp_id _) <| by
    -- The multiplications of the images under `F.mapMon` are `μ F ≫ F.map μ` by definition.
    change (Functor.LaxMonoidal.μ F A.X A.X ≫ F.map ((β_ A.X A.X).hom ≫ μ[A.X])) ≫ 𝟙 (F.obj A.X) =
      (𝟙 (F.obj A.X) ⊗ₘ 𝟙 (F.obj A.X)) ≫
        (β_ (F.obj A.X) (F.obj A.X)).hom ≫ Functor.LaxMonoidal.μ F A.X A.X ≫ F.map μ[A.X]
    rw [F.map_comp, Functor.LaxBraided.braided_assoc, id_tensorHom_id, Category.id_comp,
      Category.comp_id]

end CategoryTheory.Functor
