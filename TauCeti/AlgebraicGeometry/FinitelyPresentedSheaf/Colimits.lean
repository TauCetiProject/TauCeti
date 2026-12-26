/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Basic
import TauCeti.AlgebraicGeometry.Modules.Biprod
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Finite colimits of finitely presented sheaves

On every scheme `X`, finite direct sums and cokernels of finitely presented `𝒪_X`-modules are
finitely presented. So the category `FinitelyPresentedSheaf X` has finite colimits, and they are
computed in the category of all `𝒪_X`-modules. No Noetherian hypothesis on `X` is needed for this;
kernels of finitely presented modules are treated in
`TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Abelian` for locally Noetherian `X`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

variable (X : Scheme.{u})

/-- The category of finitely presented sheaves on a scheme has finite colimits. -/
instance : HasFiniteColimits (FinitelyPresentedSheaf X) :=
  have : HasCoequalizers (FinitelyPresentedSheaf X) :=
    Preadditive.hasCoequalizers_of_hasCokernels
  hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

/-- Finite colimits of finitely presented sheaves on a scheme are computed in the category of all
sheaves of modules. -/
instance : PreservesFiniteColimits (toModules X) :=
  inferInstanceAs (PreservesFiniteColimits (SheafOfModules.isFinitePresentation X.ringCatSheaf).ι)

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf
