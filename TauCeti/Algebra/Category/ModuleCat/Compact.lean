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

universe u v

namespace ModuleCat

/-- Modules in universe `max u v` admit coproducts indexed by a type in universe `v`.
Enable this locally when typeclass search does not infer the universe shrink. -/
theorem hasCoproducts_shrink (R : Type*) [Ring R] :
    HasCoproducts.{v} (ModuleCat.{max u v} R) := by
  let : HasColimitsOfSize.{v, v} (ModuleCat.{max u v} R) :=
    hasColimitsOfSizeShrink.{v, v, u, u} _
  infer_instance

/-- The regular module of a ring is compact for coproducts. -/
theorem isCompactForCoproducts_ring (R : Type u) [Ring R] :
    IsCompactForCoproducts (ModuleCat.of R R) :=
  (isCompactForCoproducts_iff_preservesColimitsOfShape _).2 fun _ ↦
    preservesColimitsOfShape_of_natIso (moduleCatPreadditiveCoyonedaRingIso R).symm

end ModuleCat
