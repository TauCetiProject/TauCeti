/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic

/-!
# The nerve of a product of categories

The nerve functor is a right adjoint (Mathlib's `nerveAdjunction`), so it preserves binary
products. For categories `C` and `D` with objects and morphisms in one universe,
`CategoryTheory.nerve.prodIso C D : nerve (C × D) ≅ nerve C ⊗ nerve D` is Mathlib's comparison
isomorphism `prodComparisonIso nerveFunctor (Cat.of C) (Cat.of D)`, with its source and target
written as `nerve (C × D)` and `nerve C ⊗ nerve D`. Followed by the two projections of the product,
it gives the nerves of the two projection functors of `C × D`
(`CategoryTheory.nerve.prodIso_hom_fst`, `CategoryTheory.nerve.prodIso_hom_snd`). Under this
identification, the nerve of the diagonal functor `C ⥤ C × C` is the diagonal of the nerve of `C`
(`CategoryTheory.nerve.nerveMap_diag_comp_prodIso_hom`).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe u

namespace CategoryTheory.nerve

variable (C D : Type u) [Category.{u} C] [Category.{u} D]

/-- The nerve of `C × D` is the product of the nerves of `C` and `D`: Mathlib's comparison
isomorphism for the nerve functor, which preserves products as a right adjoint. -/
noncomputable def prodIso : nerve (C × D) ≅ nerve C ⊗ nerve D :=
  prodComparisonIso nerveFunctor.{u, u} (Cat.of C) (Cat.of D)

/-- Followed by the first projection, `nerve.prodIso C D` is the nerve of the first projection
functor `C × D ⥤ C`. -/
@[reassoc (attr := simp)]
lemma prodIso_hom_fst :
    (prodIso C D).hom ≫ fst _ _ = nerveMap (CategoryTheory.Prod.fst C D) :=
  prodComparison_fst nerveFunctor.{u, u} (Cat.of C) (Cat.of D)

/-- Followed by the second projection, `nerve.prodIso C D` is the nerve of the second projection
functor `C × D ⥤ D`. -/
@[reassoc (attr := simp)]
lemma prodIso_hom_snd :
    (prodIso C D).hom ≫ snd _ _ = nerveMap (CategoryTheory.Prod.snd C D) :=
  prodComparison_snd nerveFunctor.{u, u} (Cat.of C) (Cat.of D)

/-- The nerve of the diagonal functor `C ⥤ C × C`, followed by `nerve.prodIso C C`, is the
diagonal of the nerve of `C`. -/
@[reassoc (attr := simp)]
lemma nerveMap_diag_comp_prodIso_hom :
    nerveMap (Functor.diag C) ≫ (prodIso C C).hom = lift (𝟙 (nerve C)) (𝟙 (nerve C)) := by
  -- The composites of the diagonal functor with the two projections are the identity functor,
  -- by definition.
  ext : 1
  · rw [Category.assoc, prodIso_hom_fst, lift_fst, ← Functor.nerveMap_comp,
      show Functor.diag C ⋙ CategoryTheory.Prod.fst C C = 𝟭 C from rfl, TauCeti.nerveMap_id]
  · rw [Category.assoc, prodIso_hom_snd, lift_snd, ← Functor.nerveMap_comp,
      show Functor.diag C ⋙ CategoryTheory.Prod.snd C C = 𝟭 C from rfl, TauCeti.nerveMap_id]

/-- The product comparison intertwines the product of a functor and an identity
with the product of the nerve map and the identity of a nerve. -/
@[reassoc]
lemma prodIso_hom_whiskerRight {A B : Type u} [Category.{u} A] [Category.{u} B]
    (F : A ⥤ B) :
    (prodIso A D).hom ≫ nerveMap F ▷ nerve D =
      nerveMap (F.prod (𝟭 D)) ≫ (prodIso B D).hom := by
  ext : 1
  · rw [Category.assoc, Category.assoc, prodIso_hom_fst, whiskerRight_fst,
      prodIso_hom_fst_assoc, ← Functor.nerveMap_comp, ← Functor.nerveMap_comp]
    -- Both composites apply F to the first coordinate.
    rfl
  · rw [Category.assoc, Category.assoc, prodIso_hom_snd, whiskerRight_snd,
      prodIso_hom_snd, ← Functor.nerveMap_comp]
    -- Both composites project to the second coordinate.
    rfl

end CategoryTheory.nerve
