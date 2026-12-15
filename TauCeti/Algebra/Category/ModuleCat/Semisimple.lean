/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.CategoryTheory.Semisimple.Object

import Mathlib.Algebra.Category.ModuleCat.Subobject
import TauCeti.Algebra.Category.ModuleCat.Artinian
import TauCeti.Algebra.Category.ModuleCat.Noetherian

/-!
# Semisimple objects in the category of modules

A module is a semisimple object precisely when it is semisimple as a module and has
finite length. The comparison uses the order isomorphism between categorical subobjects and
submodules.
-/

public section

open CategoryTheory

namespace ModuleCat

universe u v

/-- An object of `ModuleCat R` is semisimple exactly when the underlying module is
semisimple and has finite length. -/
@[simp]
theorem isSemisimpleObject_iff {R : Type u} [Ring R] (M : ModuleCat.{v} R) :
    IsSemisimpleObject M ↔ IsSemisimpleModule R M ∧ IsFiniteLength R M := by
  have hcomp := (subobjectModule M).complementedLattice_iff.trans
    (isSemisimpleModule_iff R M).symm
  have hart : IsArtinianObject M ↔ IsArtinian R M :=
    (CategoryTheory.isArtinianObject.is_iff M).trans (isArtinianObject_iff M)
  constructor
  · intro hM
    exact ⟨hcomp.1 hM.complementedLattice, isFiniteLength_iff_isNoetherian_isArtinian.2
      ⟨(isNoetherianObject_iff M).1 hM.isNoetherianObject, hart.1 hM.isArtinianObject⟩⟩
  · rintro ⟨hM, hlen⟩
    have := hart.2 (isFiniteLength_iff_isNoetherian_isArtinian.1 hlen).2
    exact IsSemisimpleObject.of_complementedLattice (hcomp.2 hM)

end ModuleCat
