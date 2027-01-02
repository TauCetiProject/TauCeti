/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
import TauCeti.Algebra.Category.FGModuleCat.Subobject
import TauCeti.CategoryTheory.Subobject.Equivalence

/-!
# Noetherian modules as Noetherian objects of `FGModuleCat`

A finitely generated module `M` over a ring `R` is a Noetherian object of `FGModuleCat R` exactly
when it is a Noetherian module (`FGModuleCat.isNoetherianObject_iff`): its subobjects are its
finitely generated submodules (`FGModuleCat.subobjectModule`), and the ascending chain condition on
these makes `M` Noetherian. In particular, over a left Noetherian ring every object of
`FGModuleCat R` is Noetherian. This is `ModuleCat.isNoetherianObject_iff` for finitely generated
modules.
-/

public section

namespace FGModuleCat

open CategoryTheory

universe u v

variable {R : Type v} [Ring R]

/-- A finitely generated `R`-module is a Noetherian object of `FGModuleCat R` exactly when it is a
Noetherian `R`-module. -/
@[simp]
theorem isNoetherianObject_iff (M : FGModuleCat.{u} R) :
    IsNoetherianObject M ↔ IsNoetherian R M := by
  rw [isNoetherianObject_iff_of_orderIso M.subobjectModule, isNoetherian_iff_fg_wellFounded]

/-- **A Noetherian module is a Noetherian object of `FGModuleCat R`.** Over a left Noetherian ring,
this applies to every object of `FGModuleCat R`. -/
instance isNoetherianObject_of_isNoetherian (M : FGModuleCat.{u} R) [IsNoetherian R M] :
    IsNoetherianObject M :=
  (isNoetherianObject_iff M).2 ‹_›

end FGModuleCat
