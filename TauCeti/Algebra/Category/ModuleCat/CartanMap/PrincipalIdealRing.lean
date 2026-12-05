/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Finitely generated projective modules over a principal ideal domain

Over a principal ideal domain `R`, a submodule of a finitely generated projective module is again
finitely generated and projective: it is finitely generated since `R` is Noetherian, and
torsion-free since a projective module embeds in a free one, so it is free. Hence the full
subcategory `TauCeti.finiteProjectiveModules R` is closed under subobjects, so under kernels, and
it has kernels. For `R = ℤ` this is the category `proj ℤ` of finitely generated free abelian
groups.

## Main declarations

* `TauCeti.isClosedUnderSubobjects_finiteProjectiveModules`: the instance
  `(finiteProjectiveModules R).IsClosedUnderSubobjects` for a principal ideal domain `R`.
-/

public section

namespace TauCeti

open CategoryTheory

universe u

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- **Over a principal ideal domain, finitely generated projective modules are closed under
subobjects**: a submodule of a finitely generated projective module is finitely generated and
torsion-free, hence free. -/
instance isClosedUnderSubobjects_finiteProjectiveModules :
    (finiteProjectiveModules R).IsClosedUnderSubobjects where
  prop_of_mono {M N} f _ hN := by
    obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp hN
    have hf : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).1 inferInstance
    -- `N` embeds in the free module `N →₀ R`, so `M` does too.
    obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective R N)
    have hs' : Function.Injective s :=
      Function.LeftInverse.injective (g := Finsupp.linearCombination R id) (LinearMap.congr_fun hs)
    have : Module.Finite R M := Module.Finite.of_injective f.hom hf
    have : Module.IsTorsionFree R M :=
      (hs'.comp hf).moduleIsTorsionFree _ fun r m ↦ by simp
    have : Module.Free R M := Module.free_of_finite_type_torsion_free'
    exact finiteProjectiveModules_iff.mpr ⟨inferInstance, Module.Projective.of_free⟩

end TauCeti
