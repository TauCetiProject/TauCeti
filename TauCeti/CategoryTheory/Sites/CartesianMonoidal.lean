/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.CartesianMonoidal

/-!
# Sheafification and binary products

Let `J` be a Grothendieck topology on `C` and let `A` be a category with chosen finite products.
The product comparison of sheafification `(F ⊗ G)ᵃ ⟶ Fᵃ ⊗ Gᵃ` corresponds to the product of the
units `F ⟶ Fᵃ` and `G ⟶ Gᵃ`. If sheafification preserves finite limits, then a map out of
`Fᵃ ⊗ Gᵃ` is therefore determined by its restriction to `F ⊗ G`.
-/

public section

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) {A : Type*} [Category* A]
  [CartesianMonoidalCategory A]

/-- The unit of sheafification of a product, followed by the product comparison, is the product of
the units of sheafification. -/
@[reassoc]
lemma toSheafify_comp_prodComparison_hom [HasWeakSheafify J A] (F G : Cᵒᵖ ⥤ A) :
    toSheafify J (F ⊗ G) ≫ (prodComparison (presheafToSheaf J A) F G).hom =
      toSheafify J F ⊗ₘ toSheafify J G := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [tensorHom_fst, Category.assoc, ← Sheaf.cartesianMonoidalCategoryFst_hom,
      ← ObjectProperty.FullSubcategory.comp_hom, prodComparison_fst, ← toSheafify_naturality]
  · rw [tensorHom_snd, Category.assoc, ← Sheaf.cartesianMonoidalCategorySnd_hom,
      ← ObjectProperty.FullSubcategory.comp_hom, prodComparison_snd, ← toSheafify_naturality]

variable {J} in
/-- A map out of a product of two sheafifications is determined by its restriction to the product
of the presheaves. -/
lemma presheafToSheaf_tensorObj_hom_ext [HasSheafify J A] {F G : Cᵒᵖ ⥤ A} {H : Sheaf J A}
    {f g : (presheafToSheaf J A).obj F ⊗ (presheafToSheaf J A).obj G ⟶ H}
    (h : (toSheafify J F ⊗ₘ toSheafify J G) ≫ f.hom =
      (toSheafify J F ⊗ₘ toSheafify J G) ≫ g.hom) : f = g := by
  rw [← cancel_epi (prodComparison (presheafToSheaf J A) F G)]
  refine Sheaf.hom_ext (sheafify_hom_ext _ _ _ H.property ?_)
  simpa only [ObjectProperty.FullSubcategory.comp_hom,
    toSheafify_comp_prodComparison_hom_assoc] using h

end CategoryTheory
