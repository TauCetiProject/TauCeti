/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.CategoryTheory.Subobject.Equivalence

/-!
# Noetherian modules as Noetherian objects of `ModuleCat`

A bundled module is a Noetherian object of `ModuleCat R` (Mathlib's `IsNoetherianObject`: its
subobjects satisfy the ascending chain condition) exactly when it is a Noetherian module, since
`ModuleCat.subobjectModule M` identifies its subobjects with its submodules
(`ModuleCat.isNoetherianObject_iff`), so a Noetherian module is a Noetherian object by instance.
This is the Noetherian counterpart of `ModuleCat.isArtinianObject_iff`. Over a Noetherian ring
the object property is equivalent to finite generation (`ModuleCat.isNoetherianObject_iff_finite`).
-/

public section

namespace ModuleCat

open CategoryTheory

universe u v

variable {R : Type v} [Ring R]

/-- A bundled `R`-module is a Noetherian object of `ModuleCat R` iff it is a Noetherian
`R`-module. -/
@[simp]
theorem isNoetherianObject_iff (M : ModuleCat.{u} R) :
    IsNoetherianObject M ↔ IsNoetherian R M := by
  rw [isNoetherianObject_iff_of_orderIso (subobjectModule M), isNoetherian_iff]

/-- A Noetherian `R`-module is a Noetherian object of `ModuleCat R`. -/
instance isNoetherianObject_of_isNoetherian (M : ModuleCat.{u} R) [IsNoetherian R M] :
    IsNoetherianObject M :=
  (isNoetherianObject_iff M).2 ‹_›

/-- Over a Noetherian ring, the Noetherian objects of the module category are exactly
the finitely generated modules. -/
theorem isNoetherianObject_iff_finite [IsNoetherianRing R] (M : ModuleCat.{u} R) :
    isNoetherianObject M ↔ Module.Finite R M :=
  (isNoetherianObject.is_iff M).symm.trans <| (isNoetherianObject_iff M).trans
    ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

end ModuleCat
