/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.RingTheory.Polynomial.Cyclotomic.HabiroComplete.TensorProduct

/-!
# Checks for tensor products over polynomials and over Laurent polynomials

The derived tensor square of `R[q,q⁻¹]` over `R[q]` is `R[q,q⁻¹]`, and the completed tensor product
over `R[q]` of two objects of `D(R[q,q⁻¹])` is Habiro-complete and is computed over `R[q,q⁻¹]`. The
general comparison also applies to the projection of a product ring onto a factor.
-/

universe w w' u

open Polynomial CategoryTheory MonoidalCategory DerivedCategory

namespace TauCeti.Examples

section Laurent

open LaurentPolynomial

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R[X])]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R[T;T⁻¹])]

-- `R[q,q⁻¹] ⊗ᴸ R[q,q⁻¹] ≅ R[q,q⁻¹]` over `R[q]`.
noncomputable example :
    letI L := (ModuleCat.restrictScalars (toLaurent : R[X] →+* R[T;T⁻¹])).mapDerivedCategory.obj
      ((singleFunctor (ModuleCat.{u} R[T;T⁻¹]) 0).obj (𝟙_ _))
    ((derivedTensor (ModuleCat.{u} R[X])).obj L).obj L ≅ L :=
  ((restrictScalarsDerivedTensorIso _ (flat_toLaurent R)).app _).app _ ≪≫
    (ModuleCat.restrictScalars (toLaurent : R[X] →+* R[T;T⁻¹])).mapDerivedCategory.mapIso
      ((derivedTensorLeftUnitor (ModuleCat.{u} R[T;T⁻¹])).app _)

-- The restriction of a completed tensor product over `R[q,q⁻¹]` is Habiro-complete, because it is a
-- completed tensor product over `R[q]`.
example (M N : DerivedCategory (ModuleCat.{u} R[T;T⁻¹])) :
    habiroComplete R
      ((ModuleCat.restrictScalars (toLaurent : R[X] →+* R[T;T⁻¹])).mapDerivedCategory.obj
        (((completedDerivedTensorAt
          (.closure (Set.range fun n : ℕ ↦ (T (n + 1) - 1 : R[T;T⁻¹])))).obj M).obj N)) := by
  rw [habiroComplete_eq_derivedCompleteAt]
  exact (ObjectProperty.prop_iff_of_iso _
    (((habiroCompletedTensorLaurentIso R).app M).app N)).1
      (derivedCompleteAt_derivedCompletionAt_obj _ _)

end Laurent

-- Restriction of scalars along the projection `A × B → A` commutes with derived tensor products.
-- The projection is flat because it is the localization at the idempotent `(1, 0)`.
noncomputable example {A B : Type u} [CommRing A] [CommRing B]
    [HasDerivedCategory.{w} (ModuleCat.{u} (A × B))] [HasDerivedCategory.{w'} (ModuleCat.{u} A)] :
    (ModuleCat.restrictScalars (RingHom.fst A B)).derivedTensorOfMap ≅
      (ModuleCat.restrictScalars (RingHom.fst A B)).mapDerivedTensor :=
  haveI := (RingHom.fst A B).full_restrictScalars Prod.fst_surjective
  restrictScalarsDerivedTensorIso _ <| by
    let _ := (RingHom.fst A B).toAlgebra
    have : IsLocalization.Away ((1, 0) : A × B) A :=
      IsLocalization.away_of_isIdempotentElem_of_mul (by simp [IsIdempotentElem])
        (fun x y ↦ by simp [RingHom.algebraMap_toAlgebra, Prod.ext_iff]) Prod.fst_surjective
    exact IsLocalization.flat A (.powers ((1, 0) : A × B))

end TauCeti.Examples
