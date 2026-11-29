/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Presentable.Finite

import TauCeti.CategoryTheory.Preadditive.ModCat.Presentable
import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj

/-!
# Finite presentability in the category of modules over a ring

Via the one-object preadditive category of a ring, finite presentation by generators and
relations agrees with preservation of filtered colimits by the covariant Hom functor.
-/

public section

universe u

open CategoryTheory TauCeti

namespace ModuleCat

/-- A left module over a ring is finitely presented if and only if it is finitely presentable
in the module category. -/
theorem finitePresentation_iff_isFinitelyPresentable {A : Type u} [Ring A]
    (M : ModuleCat.{u} A) :
    Module.FinitePresentation A M ↔ IsFinitelyPresentable.{u} M := by
  have := Cardinal.fact_isRegular_aleph0.{u}
  exact (isFinitelyPresentedFunctor_moduleCatEquivModCat_iff M).symm.trans
    (ModCat.isFinitelyPresentedFunctor_iff_isFinitelyPresentable.trans
      (isCardinalPresentable_iff_of_isEquivalence M Cardinal.aleph0
        (moduleCatEquivModCat A).functor))

end ModuleCat
