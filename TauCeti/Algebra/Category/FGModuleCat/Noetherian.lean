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
import TauCeti.CategoryTheory.Subobject.Equivalence
import TauCeti.CategoryTheory.Subobject.FullSubcategory

/-!
# Finitely generated modules over a Noetherian ring are Noetherian objects

Over a left Noetherian ring `R`, every object of `FGModuleCat R` is Noetherian
(`FGModuleCat.isNoetherianObject`): the subobjects of a finitely generated module `M` in
`FGModuleCat R` are its submodules, which satisfy the ascending chain condition.
-/

public section

namespace FGModuleCat

open CategoryTheory

universe u v

variable {R : Type v} [Ring R]

/-- **Over a left Noetherian ring, every finitely generated module is a Noetherian object of
`FGModuleCat R`.** -/
instance isNoetherianObject [IsNoetherianRing R] (M : FGModuleCat.{u} R) :
    IsNoetherianObject M :=
  (isNoetherianObject_iff_of_orderIso (ObjectProperty.subobjectOrderIso _ M)).2
    ((ModuleCat.isNoetherianObject_iff_finite M.obj).2 ((ModuleCat.isFG_iff M.obj).1 M.property))

end FGModuleCat
