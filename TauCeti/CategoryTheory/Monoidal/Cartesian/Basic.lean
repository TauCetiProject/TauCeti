/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# The product comparison map, lifts and the braiding

For a functor `F` between cartesian monoidal categories, the comparison map
`CartesianMonoidalCategory.prodComparison F A B : F (A ⊗ B) ⟶ F A ⊗ F B` sends the image of a
lift `lift f g` to the lift of the images `lift (F.map f) (F.map g)`, and it commutes with the
braidings, which swap the factors.  The latter is the analogue for chosen finite products of
Mathlib's `CategoryTheory.Limits.map_braiding_hom_comp_prodComparison`.

A morphism `r : T ⟶ Y ⊗ Z` with second component `z` is `lift y z` for its first component `y`, so
there is a unique such `r` with a property `P` if and only if there is a unique `y` with
`P (lift y z)` (`CategoryTheory.CartesianMonoidalCategory.existsUnique_comp_snd_eq_and_iff`).
-/

public section

namespace CategoryTheory.Functor

open MonoidalCategory CartesianMonoidalCategory

variable {C D : Type*} [Category* C] [Category* D] [CartesianMonoidalCategory C]
  [CartesianMonoidalCategory D] (F : C ⥤ D)

/-- The product comparison map sends the image of a lift to the lift of the images. -/
@[reassoc (attr := simp)]
lemma map_lift_prodComparison {T A B : C} (f : T ⟶ A) (g : T ⟶ B) :
    F.map (lift f g) ≫ prodComparison F A B = lift (F.map f) (F.map g) := by
  ext <;> simp [← Functor.map_comp]

variable [BraidedCategory C] [BraidedCategory D]

/-- The product comparison map commutes with the braidings. -/
@[reassoc]
lemma map_braiding_hom_comp_prodComparison (A B : C) :
    F.map (β_ A B).hom ≫ prodComparison F B A =
      prodComparison F A B ≫ (β_ (F.obj A) (F.obj B)).hom := by
  ext <;> simp [← Functor.map_comp]

end CategoryTheory.Functor

namespace CategoryTheory.CartesianMonoidalCategory

open MonoidalCategory

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]

/-- The morphisms `r : T ⟶ Y ⊗ Z` with `r ≫ snd Y Z = z` are the morphisms `lift y z`, so there is
a unique such `r` with a property `P` if and only if there is a unique `y` with `P (lift y z)`. -/
lemma existsUnique_comp_snd_eq_and_iff {T Y Z : C} (z : T ⟶ Z) (P : (T ⟶ Y ⊗ Z) → Prop) :
    (∃! r : T ⟶ Y ⊗ Z, r ≫ snd Y Z = z ∧ P r) ↔ ∃! y : T ⟶ Y, P (lift y z) := by
  have hr {r : T ⟶ Y ⊗ Z} (hr : r ≫ snd Y Z = z) : lift (r ≫ fst Y Z) z = r := by
    rw [← hr, lift_comp_fst_snd]
  refine ⟨fun ⟨r, ⟨hz, hP⟩, hu⟩ ↦ ⟨r ≫ fst Y Z, by dsimp only; rwa [hr hz], fun y hy ↦ ?_⟩,
    fun ⟨y, hy, hu⟩ ↦ ⟨lift y z, ⟨lift_snd _ _, hy⟩, fun r ⟨hz, hP⟩ ↦ ?_⟩⟩
  · rw [← hu _ ⟨lift_snd _ _, hy⟩, lift_fst]
  · rw [← hr hz, hu (r ≫ fst Y Z) (by dsimp only; rwa [hr hz])]

/-- Interchanging the middle factors in a tensor of two lifts pairs the first components
together and the second components together. -/
@[reassoc]
lemma tensorHom_lift_tensorμ [BraidedCategory C] {S T W X Y Z : C}
    (f : S ⟶ W) (g : S ⟶ X) (h : T ⟶ Y) (i : T ⟶ Z) :
    (lift f g ⊗ₘ lift h i) ≫ tensorμ W X Y Z = lift (f ⊗ₘ h) (g ⊗ₘ i) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, tensorμ_fst, tensorHom_comp_tensorHom, lift_fst, lift_fst, lift_fst]
  · rw [Category.assoc, tensorμ_snd, tensorHom_comp_tensorHom, lift_snd, lift_snd, lift_snd]

end CategoryTheory.CartesianMonoidalCategory
