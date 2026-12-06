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

/-!
# Noetherian modules as Noetherian objects of `ModuleCat`

A bundled module is a Noetherian object of `ModuleCat R` (Mathlib's `IsNoetherianObject`: its
subobjects satisfy the ascending chain condition) exactly when it is a Noetherian module, since
`ModuleCat.subobjectModule M` identifies its subobjects with its submodules
(`ModuleCat.isNoetherianObject_iff`). This is the Noetherian counterpart of
`ModuleCat.isArtinianObject_iff`.
-/

public section

namespace ModuleCat

open CategoryTheory

universe u v

variable {R : Type v} [Ring R]

/-- A bundled `R`-module is a Noetherian object of `ModuleCat R` iff it is a Noetherian
`R`-module. -/
theorem isNoetherianObject_iff (M : ModuleCat.{u} R) :
    IsNoetherianObject M ↔ IsNoetherian R M := by
  refine (isNoetherianObject.is_iff M).trans (Iff.trans ?_ isNoetherian_iff.symm)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : WellFoundedGT (Subobject M) := h
    exact (subobjectModule M).symm.strictMono.wellFoundedGT
  · exact (subobjectModule M).strictMono.wellFoundedGT

end ModuleCat
