/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.FiniteLength
public import TauCeti.CategoryTheory.Semisimple.Object

import Mathlib.Algebra.Category.ModuleCat.Subobject
import TauCeti.Algebra.Category.ModuleCat.Length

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
  have hlen : CategoryTheory.length M ≠ ⊤ ↔ IsFiniteLength R M := by
    rw [ModuleCat.length_eq, Module.length_ne_top_iff]
  refine ⟨fun hM ↦ ⟨hcomp.1 hM.complementedLattice, hlen.1 hM.length_ne_top⟩, fun ⟨hM, h⟩ ↦ ?_⟩
  have := isArtinianObject_of_length_ne_top (hlen.2 h)
  exact (hcomp.2 hM).isSemisimpleObject

end ModuleCat
