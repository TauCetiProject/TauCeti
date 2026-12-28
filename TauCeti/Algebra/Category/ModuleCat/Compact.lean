/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.CategoryTheory.Preadditive.Compact.Basic

import Mathlib.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable

/-!
# Compactness of the regular module

Evaluation at one identifies additive Hom from the regular module with the
forgetful functor to abelian groups, which preserves coproducts.
-/

public section

open CategoryTheory Limits TauCeti

universe u

namespace ModuleCat

/-- The regular module of a ring is compact for coproducts. -/
theorem isCompactForCoproducts_of_ring (R : Type u) [Ring R] :
    IsCompactForCoproducts (ModuleCat.of R R) :=
  (isCompactForCoproducts_iff_preservesColimitsOfShape _).2 fun _ ↦
    preservesColimitsOfShape_of_natIso (moduleCatPreadditiveCoyonedaRingIso R).symm

end ModuleCat
