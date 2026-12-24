/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Polynomial.Cyclotomic.HabiroComplete.TensorProduct

/-!
# Checks for tensor products over polynomials and over Laurent polynomials

The derived tensor square of `R[q,q⁻¹]` over `R[q]` is `R[q,q⁻¹]`, and the completed tensor product
over `R[q]` of two objects of `D(R[q,q⁻¹])` is Habiro-complete and is computed over `R[q,q⁻¹]`.
-/

universe w w' u

open Polynomial LaurentPolynomial CategoryTheory MonoidalCategory DerivedCategory

namespace TauCeti.Examples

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

end TauCeti.Examples
