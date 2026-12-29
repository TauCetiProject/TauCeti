/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Balanced.Functor
public import Mathlib.CategoryTheory.Equivalence

/-!
# Descent across a supplied balanced product representation

DSPS Definition 3.2, author manuscript p. 15, supplies an equivalence including
balanced natural transformations. The equivalence below is explicitly identified
with postcomposition of the supplied product bifunctor, in the category of balanced
bifunctors. No existence theorem for the product category is asserted.

Integration aided by Muse Spark and Codex.
-/

public section
noncomputable section

namespace TauCeti

open CategoryTheory MonoidalCategory

variable (R C M N U P : Type*) [Semiring R] [Category C] [MonoidalCategory C]
  [Category M] [Category N] [Category U] [Category P]
  [MonoidalRightAction C M] [MonoidalLeftAction C N]
  [Preadditive M] [Preadditive N] [Preadditive U] [Preadditive P]
  [Linear R M] [Linear R N] [Linear R U] [Linear R P]

/-- The balanced product representing equivalence at a given target, with its actual
precomposition functor and the DSPS additive, linear and right-exact object restrictions. -/
structure BalancedProductRepresentation where
  /-- The representing balanced product bifunctor. -/
  product : BalancedBifunctor C M N U
  /-- The separate properties of the representing bifunctor. -/
  rex : SeparatelyRexLinear R product.toFunctor
  /-- The representing equivalence includes balanced natural transformations. -/
  equivalence : (rexLinearFunctors R (M := U) (P := P)).FullSubcategory ≌
    (rexLinearBalanced R (C := C) (M := M) (N := N) (P := P)).FullSubcategory
  /-- This equivalence is naturally identified with the actual balanced precomposition functor. -/
  comparison : equivalence.functor ⋙ (rexLinearBalanced R (C := C) (M := M)
    (N := N) (P := P)).ι ≅ (rexLinearFunctors R (M := U) (P := P)).ι ⋙
      product.postcomposeFunctor

namespace BalancedProductRepresentation

variable {R C M N U P} (E : BalancedProductRepresentation R C M N U P)

/-- The chosen inverse of the representing equivalence factors each balanced bifunctor
through the given product, naturally in all balanced transformations. -/
@[expose] def representationIso :
    E.equivalence.inverse ⋙ (rexLinearFunctors R (M := U) (P := P)).ι ⋙
      E.product.postcomposeFunctor ≅
        (rexLinearBalanced R (C := C) (M := M) (N := N) (P := P)).ι :=
  ((Functor.whiskeringLeft _ _ _).obj E.equivalence.inverse).mapIso E.comparison.symm ≪≫
    ((Functor.whiskeringRight _ _ _).obj
      (rexLinearBalanced R (C := C) (M := M) (N := N) (P := P)).ι).mapIso
        E.equivalence.counitIso

variable {F G : (rexLinearBalanced R (C := C) (M := M) (N := N) (P := P)).FullSubcategory}

/-- A descended natural isomorphism, with its precise factorization in the balanced category. -/
structure DescendedIso (i : F ≅ G) where
  /-- The descended isomorphism between additive linear right-exact functors on the product. -/
  iso : (E.equivalence.inverse.obj F).obj ≅ (E.equivalence.inverse.obj G).obj
  /-- Its precomposition is the prescribed comparison, through the representing identifications. -/
  factors : E.product.postcomposeFunctor.map iso.hom ≫ (E.representationIso.app G).hom =
    (E.representationIso.app F).hom ≫ i.hom.hom

/-- Descend a balanced isomorphism through the representing equivalence, retaining the
factorization diagram and hence every component and coherence. -/
@[expose] def descend (i : F ≅ G) : E.DescendedIso i where
  iso := (rexLinearFunctors R (M := U) (P := P)).ι.mapIso
    (E.equivalence.inverse.mapIso i)
  factors := E.representationIso.hom.naturality i.hom

/-- The descended comparison evaluates on each actual product representative to the
prescribed balanced comparison, through the representing identifications. -/
theorem DescendedIso.component {i : F ≅ G} (d : E.DescendedIso i) (m : M) (n : N) :
    d.iso.hom.app ((E.product.toFunctor.obj m).obj n) ≫
      (((E.representationIso.app G).hom.hom.app m).app n) =
        (((E.representationIso.app F).hom.hom.app m).app n) ≫
          ((i.hom.hom.hom.app m).app n) :=
  congrArg (fun f => (f.hom.app m).app n) d.factors

end BalancedProductRepresentation
end TauCeti
