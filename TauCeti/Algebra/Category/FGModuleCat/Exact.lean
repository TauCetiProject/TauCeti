/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.Abelian

/-!
# Finitely generated modules are extension closed

Over any ring `R`, the middle term of a short exact sequence of `R`-modules with finitely
generated ends is finitely generated. Equivalently, `ModuleCat.isFG R` is closed under extensions
for the canonical exact structure of the abelian category `ModuleCat R`, which gives the instance
of Mathlib's `CategoryTheory.ObjectProperty.IsClosedUnderExtensions` for `ModuleCat.isFG R`.

## Main statements

* `TauCeti.isExtensionClosed_finiteModules`: `ModuleCat.isFG R` is extension closed.
* `TauCeti.shortExact_map_isFG_ι_iff`: over a noetherian ring, a short complex of
  finitely generated modules is short exact if and only if its image in all modules is.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe u v

variable (R : Type u) [Ring R]

/-- **The finitely generated modules are extension closed**: the middle term of a short exact
sequence with finitely generated ends is finitely generated. -/
theorem isExtensionClosed_finiteModules :
    (ExactStructure.abelian (ModuleCat.{v} R)).IsExtensionClosed (ModuleCat.isFG R) where
  prop_X₂ {S} hS h₁ h₃ := by
    rw [ExactStructure.abelian_conflation] at hS
    have : Module.Finite R S.X₁ := (ModuleCat.isFG_iff S.X₁).mp h₁
    have : Module.Finite R S.X₃ := (ModuleCat.isFG_iff S.X₃).mp h₃
    exact (ModuleCat.isFG_iff S.X₂).mpr <|
      Module.Finite.of_exact (f := S.f.hom) (g := S.g.hom)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact)
      hS.moduleCat_surjective_g

instance : (ModuleCat.isFG.{v} R).IsClosedUnderExtensions :=
  (ExactStructure.isExtensionClosed_abelian_iff _).1 (isExtensionClosed_finiteModules R)

/-- **Short exactness of a complex of finitely generated modules is detected in all
modules**: over a noetherian ring, a short complex of finitely generated modules is short
exact if and only if its image under the inclusion into all modules is short exact. -/
theorem shortExact_map_isFG_ι_iff [IsNoetherianRing R]
    {C : ShortComplex (FGModuleCat.{v} R)} :
    (C.map (ModuleCat.isFG R).ι).ShortExact ↔ C.ShortExact :=
  -- `(ModuleCat.isFG R).ι` is definitionally `forget₂ (FGModuleCat R) (ModuleCat R)`:
  -- the identification holds by `rfl`, and Mathlib's `shortExact_map_iff` is stated for
  -- `forget₂`, so it applies to the image under `ι` through this definitional equality.
  CategoryTheory.ShortExact.shortExact_map_iff
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))

end TauCeti
