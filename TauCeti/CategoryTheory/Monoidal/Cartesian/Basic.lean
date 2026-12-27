/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Functors between cartesian monoidal categories: products and units

For a functor `F` between cartesian monoidal categories, the comparison map
`CartesianMonoidalCategory.prodComparison F A B : F (A ⊗ B) ⟶ F A ⊗ F B` sends the image of a
lift `lift f g` to the lift of the images `lift (F.map f) (F.map g)`, and it commutes with the
braidings, which swap the factors.  The latter is the analogue for chosen finite products of
Mathlib's `CategoryTheory.Limits.map_braiding_hom_comp_prodComparison`.

For the unit objects, `CategoryTheory.Functor.unitPrecomp F` is the morphism from the presheaf
represented by the unit of the source to the restriction along `F` of the presheaf represented by
the unit of the target.
-/

public section

namespace CategoryTheory.Functor

open MonoidalCategory CartesianMonoidalCategory Opposite

variable {C D : Type*} [Category* C] [Category* D] [CartesianMonoidalCategory C]
  [CartesianMonoidalCategory D] (F : C ⥤ D)

/-- The product comparison map sends the image of a lift to the lift of the images. -/
@[reassoc (attr := simp)]
lemma map_lift_prodComparison {T A B : C} (f : T ⟶ A) (g : T ⟶ B) :
    F.map (lift f g) ≫ prodComparison F A B = lift (F.map f) (F.map g) := by
  ext <;> simp [← Functor.map_comp]

section UnitPrecomp

universe v u₁ u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {D : Type u₁}
  [Category.{v} D] [CartesianMonoidalCategory D] (P : D ⥤ C)

/-- The morphism from the presheaf represented by the unit object of `D` to the restriction along
`P : D ⥤ C` of the presheaf represented by the unit object of `C`: it sends the morphism `T ⟶ 𝟙_ D`
to the morphism `P.obj T ⟶ 𝟙_ C`. It is exposed so that statements about the values of strong
transformations induced by it typecheck. -/
@[expose]
def unitPrecomp : yoneda.obj (𝟙_ D) ⟶ P.op ⋙ yoneda.obj (𝟙_ C) where
  app T := ↾fun _ ↦ toUnit (P.obj T.unop)
  naturality _ _ _ := by ext; exact toUnit_unique (X := P.obj _) _ _

/-- The value of `unitPrecomp`. It is not a `simp` lemma because `simp` unfolds the sections of
representable presheaves in its left-hand side. -/
lemma unitPrecomp_app {T : D} (t : T ⟶ 𝟙_ D) :
    P.unitPrecomp.app (op T) t = toUnit (P.obj T) :=
  (rfl)

end UnitPrecomp

variable [BraidedCategory C] [BraidedCategory D]

/-- The product comparison map commutes with the braidings. -/
@[reassoc]
lemma map_braiding_hom_comp_prodComparison (A B : C) :
    F.map (β_ A B).hom ≫ prodComparison F B A =
      prodComparison F A B ≫ (β_ (F.obj A) (F.obj B)).hom := by
  ext <;> simp [← Functor.map_comp]

end CategoryTheory.Functor
