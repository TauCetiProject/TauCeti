/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Simple
public import TauCeti.Algebra.Category.FGModuleCat.Basic

/-!
# Simple finitely generated modules

The simple objects of the category of finitely generated modules over a ring are the simple
modules. The ring need not be Noetherian, although kernels of maps between finitely generated
modules can then fail to be finitely generated.
-/

public section

open CategoryTheory

namespace FGModuleCat

universe u v

/-- A finitely generated module is a simple object of the category of finitely generated modules
exactly when it is a simple module. -/
theorem simple_iff_isSimpleModule {R : Type u} [Ring R] (X : FGModuleCat.{v} R) :
    Simple X ↔ IsSimpleModule R X := by
  let F := (ModuleCat.isFG.{v} R).ι
  constructor
  · intro hX
    rw [isSimpleModule_iff_toSpanSingleton_surjective]
    refine ⟨not_subsingleton_iff_nontrivial.mp fun h ↦ Simple.not_isZero X
      (Limits.IsZero.of_full_of_faithful_of_isZero F X
        (ModuleCat.isZero_of_subsingleton X.obj)), fun x hx ↦ ?_⟩
    -- The cyclic submodule of `x` is a nonzero finitely generated subobject.
    let N := Submodule.span R {x}
    let i : FGModuleCat.of R N ⟶ X := FGModuleCat.ofHom N.subtype
    have : Mono i := F.mono_of_mono_map ((ModuleCat.mono_iff_injective _).mpr N.injective_subtype)
    have hi : i ≠ 0 := fun h ↦ hx <| congrArg
      (fun f : FGModuleCat.of R N ⟶ X ↦ f.hom.hom ⟨x, Submodule.mem_span_singleton_self x⟩) h
    have := isIso_of_mono_of_ne_zero hi
    have hN : Function.Surjective N.subtype :=
      (ModuleCat.epi_iff_surjective (F.map i)).mp inferInstance
    intro y
    obtain ⟨⟨z, hz⟩, rfl⟩ := hN y
    exact Submodule.mem_span_singleton.mp hz
  · intro hX
    have : Simple (F.obj X) := (simple_iff_isSimpleModule' X.obj).mpr hX
    exact F.simple_of_simple_obj X

end FGModuleCat
