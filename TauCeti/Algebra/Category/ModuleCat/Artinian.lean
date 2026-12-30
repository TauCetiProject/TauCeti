/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.Artinian.Module
public import TauCeti.CategoryTheory.Abelian.SerreClass.Artinian
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
import Mathlib.Algebra.Category.ModuleCat.Subobject

/-!
# Artinian modules as an object property of `ModuleCat`

This file bridges Mathlib's categorical Artinian object property
`CategoryTheory.isArtinianObject : ObjectProperty (ModuleCat R)` with `IsArtinian R M` via
`ModuleCat.subobjectModule M` (`ModuleCat.isArtinianObject_iff`), so that an Artinian module is an
Artinian object by instance. Closure under quotients comes from the general Serre-class instance;
closure under binary and finite products follows from extension closure.

As a consequence, the full subcategory
`(CategoryTheory.isArtinianObject (C := ModuleCat R)).FullSubcategory` is abelian (via
`Mathlib.CategoryTheory.Abelian.Subcategory`), and its inclusion into `ModuleCat R` preserves
finite limits and finite colimits (via `TauCeti.CategoryTheory.ObjectProperty.Kernels`).
-/

public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits

universe u v

variable {R : Type v} [Ring R]

/-- A bundled `R`-module is a categorical Artinian object iff it is an Artinian `R`-module. -/
@[simp]
theorem isArtinianObject_iff (M : ModuleCat.{u} R) :
    isArtinianObject M ↔ IsArtinian R M :=
  ⟨fun h ↦ have : WellFoundedLT (Subobject M) := h
    (subobjectModule M).symm.toOrderEmbedding.wellFoundedLT,
   fun h ↦ have : WellFoundedLT (Submodule R M) := h
    (subobjectModule M).toOrderEmbedding.wellFoundedLT⟩

/-- An Artinian `R`-module is an Artinian object of `ModuleCat R`. -/
instance isArtinianObject_of_isArtinian (M : ModuleCat.{u} R) [IsArtinian R M] :
    IsArtinianObject M :=
  ⟨(isArtinianObject_iff M).2 ‹_›⟩

end ModuleCat
