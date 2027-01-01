/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.FiniteLength
public import TauCeti.CategoryTheory.Semisimple.Object

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Subobject
import TauCeti.Algebra.Category.ModuleCat.Injective.Semisimple
import TauCeti.Algebra.Category.ModuleCat.Length
import TauCeti.CategoryTheory.Abelian.Injective.Basic

/-!
# Semisimple objects in the category of modules

A module is a semisimple object precisely when it is semisimple as a module and has
finite length. The comparison uses the order isomorphism between categorical subobjects and
submodules. Over a semisimple ring, all monomorphisms and epimorphisms split,
including those between modules of infinite length. The instances
`ModuleCat.splitMonoCategory_of_isSemisimpleRing` and
`ModuleCat.splitEpiCategory_of_isSemisimpleRing` give the two splittings.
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

/-- Over a semisimple ring every monomorphism of modules has a retraction. -/
instance splitMonoCategory_of_isSemisimpleRing (R : Type u) [Ring R] [IsSemisimpleRing R] :
    SplitMonoCategory (ModuleCat.{v} R) where
  isSplitMono_of_mono {X _} f _ :=
    (TauCeti.injective_iff_forall_isSplitMono X).mp inferInstance f

/-- Over a semisimple ring every epimorphism of modules has a section. -/
instance splitEpiCategory_of_isSemisimpleRing (R : Type u) [Ring R] [IsSemisimpleRing R] :
    SplitEpiCategory (ModuleCat.{v} R) where
  isSplitEpi_of_epi {_ Y} f _ :=
    haveI := Module.projective_of_isSemisimpleRing R Y
    IsSplitEpi.mk' ⟨Projective.factorThru (𝟙 Y) f, Projective.factorThru_comp _ _⟩

end ModuleCat
