/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Flat modules under restriction of scalars

Restriction of scalars along a flat homomorphism of commutative rings sends flat modules to flat
modules (`RingHom.Flat.flat_restrictScalars_obj`). This is transitivity of flatness
(`Module.Flat.trans`) for the values of the functor `ModuleCat.restrictScalars`.
-/

public section

universe v u₁ u₂

namespace RingHom.Flat

variable {A : Type u₁} {B : Type u₂} [CommRing A] [CommRing B] {f : A →+* B}

/-- Restriction of scalars along a flat ring homomorphism `f : A →+* B` sends every flat `B`-module
to a flat `A`-module. -/
theorem flat_restrictScalars_obj (hf : f.Flat) (M : ModuleCat.{v} B) [Module.Flat B M] :
    Module.Flat A ((ModuleCat.restrictScalars f).obj M) :=
  letI := f.toAlgebra
  letI := Module.compHom M f
  haveI : IsScalarTower A B M := .of_algebraMap_smul fun _ _ ↦ rfl
  haveI : Module.Flat A B := hf
  Module.Flat.trans A B M

end RingHom.Flat
