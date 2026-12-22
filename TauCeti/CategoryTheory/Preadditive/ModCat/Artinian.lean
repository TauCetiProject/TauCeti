/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule

import TauCeti.CategoryTheory.Subobject.Equivalence

/-!
# Artinian modules over a preadditive category

A module `F : ModCat C` is Artinian (Mathlib's `IsArtinianObject`) when its subobjects satisfy the
descending chain condition, equivalently its concrete submodules do
(`TauCeti.ModCat.isArtinianObject_iff_wellFoundedLT_submodule`). The Noetherian counterpart is
`TauCeti.ModCat.isNoetherianObject_iff_wellFoundedGT_submodule`.
-/

public section

open CategoryTheory

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A module is Artinian exactly when its concrete submodules satisfy the descending chain
condition. -/
theorem isArtinianObject_iff_wellFoundedLT_submodule (F : ModCat.{w} C) :
    IsArtinianObject F ↔ WellFoundedLT (Submodule F) :=
  isArtinianObject_iff_of_orderIso (Submodule.orderIsoSubobject F).symm

end TauCeti.ModCat
