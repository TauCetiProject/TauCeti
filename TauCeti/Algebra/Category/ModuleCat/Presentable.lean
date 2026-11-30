/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Presentable
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj

/-!
# Finite presentability in the category of modules over a ring

A module over an arbitrary ring is finitely presentable as an object of `ModuleCat` exactly
when it has a finite module presentation. The equivalence with modules over a one-object
preadditive category identifies the two notions.
-/

public section

universe u

open CategoryTheory TauCeti

namespace ModuleCat

variable {A : Type u} [Ring A]

/-- Finite presentability of a left module is equivalent to finite presentation over its
coefficient ring. -/
theorem isFinitelyPresentable_iff_finitePresentation (M : ModuleCat.{u} A) :
    IsFinitelyPresentable.{u} M ↔ Module.FinitePresentation A M := by
  let F := (moduleCatEquivModCat A).functor
  have := Cardinal.fact_isRegular_aleph0.{u}
  exact (isCardinalPresentable_iff_of_isEquivalence M Cardinal.aleph0 F).symm.trans
    ((TauCeti.ModCat.isFinitelyPresentable_iff_isFinitelyPresentedFunctor (F.obj M)).trans
      (isFinitelyPresentedFunctor_moduleCatEquivModCat_iff M))

end ModuleCat
