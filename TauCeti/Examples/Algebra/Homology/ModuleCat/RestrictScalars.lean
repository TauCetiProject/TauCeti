/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.ModuleCat.KFlat.RestrictScalars
import TauCeti.RingTheory.RingHom.Flat

/-!
# Checks for restriction of scalars and the derived tensor product

Restriction of scalars along the projection of a product ring onto a factor commutes with derived
tensor products.
-/

universe w w' u

open CategoryTheory

namespace TauCeti.Examples

-- Restriction of scalars along the projection `A × B → A` commutes with derived tensor products.
noncomputable example {A B : Type u} [CommRing A] [CommRing B]
    [HasDerivedCategory.{w} (ModuleCat.{u} (A × B))] [HasDerivedCategory.{w'} (ModuleCat.{u} A)] :
    (ModuleCat.restrictScalars (RingHom.fst A B)).derivedTensorOfMap ≅
      (ModuleCat.restrictScalars (RingHom.fst A B)).mapDerivedTensor :=
  haveI := (RingHom.fst A B).full_restrictScalars Prod.fst_surjective
  restrictScalarsDerivedTensorIso _ (RingHom.Flat.fst A B)

end TauCeti.Examples
