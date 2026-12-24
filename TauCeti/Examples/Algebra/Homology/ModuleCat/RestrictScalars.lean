/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.Flat.Localization
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.ModuleCat.KFlat.RestrictScalars

/-!
# Checks for restriction of scalars and the derived tensor product

Restriction of scalars along the projection of a product ring onto a factor commutes with derived
tensor products.
-/

universe w w' u

open CategoryTheory

namespace TauCeti.Examples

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
