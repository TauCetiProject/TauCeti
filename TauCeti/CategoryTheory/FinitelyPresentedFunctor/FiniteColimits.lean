/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.Basic

import Mathlib.CategoryTheory.Limits.FullSubcategory
import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Finite colimits of finitely presented functors

The full subcategory of finitely presented functors has finite colimits computed in the
ambient functor category. It inherits them from its finite coproducts and cokernels.
-/

public section

open CategoryTheory Limits

namespace TauCeti

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- The property of being a finitely presented functor is closed under finite colimits. -/
instance : (isFinitelyPresentedFunctor C).IsClosedUnderFiniteColimits where
  isClosedUnderColimitsOfShape J _ _ := by
    let P := isFinitelyPresentedFunctor C
    let : HasCoequalizers P.FullSubcategory := Preadditive.hasCoequalizers_of_hasCokernels
    let : HasFiniteColimits P.FullSubcategory :=
      hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts
    exact P.isClosedUnderColimitsOfShape_of_preservesColimitsOfShape_ι J

end TauCeti
