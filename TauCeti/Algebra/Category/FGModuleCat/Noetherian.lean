/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.Noetherian
import TauCeti.CategoryTheory.Subobject.FullSubcategory

/-!
# Noetherian modules are Noetherian objects of the category of finitely generated modules

A Noetherian module `M` is a Noetherian object of `FGModuleCat R`
(`FGModuleCat.isNoetherianObject_of_isNoetherian`): the subobjects of `M` in `FGModuleCat R` embed
into those in `ModuleCat R`, which are the submodules of `M` and satisfy the ascending chain
condition. In particular, over a left Noetherian ring every object of `FGModuleCat R` is Noetherian.
-/

public section

namespace FGModuleCat

open CategoryTheory

universe u v

variable {R : Type v} [Ring R]

/-- **A Noetherian module is a Noetherian object of `FGModuleCat R`.** Over a left Noetherian ring,
this applies to every object of `FGModuleCat R`. -/
instance isNoetherianObject_of_isNoetherian (M : FGModuleCat.{u} R) [IsNoetherian R M] :
    IsNoetherianObject M :=
  have : IsNoetherianObject M.obj := ModuleCat.isNoetherianObject_of_isNoetherian M.obj
  (isNoetherianObject.is_iff M).2
    ((ModuleCat.isFG R).subobjectOrderEmbedding M).strictMono.wellFoundedGT

end FGModuleCat
