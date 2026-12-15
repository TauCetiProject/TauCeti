/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# The nerve of a product of categories

The nerve functor is a right adjoint (Mathlib's `nerveAdjunction`), so it preserves binary
products. For categories `C` and `D` with objects and morphisms in one universe,
`CategoryTheory.nerve.prodIso C D : nerve (C × D) ≅ nerve C ⊗ nerve D` is Mathlib's comparison
isomorphism `prodComparisonIso nerveFunctor (Cat.of C) (Cat.of D)`, with its source and target
written as `nerve (C × D)` and `nerve C ⊗ nerve D`. Followed by the two projections of the product,
it gives the nerves of the two projection functors of `C × D`
(`CategoryTheory.nerve.prodIso_hom_fst`, `CategoryTheory.nerve.prodIso_hom_snd`).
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

end CategoryTheory.nerve
