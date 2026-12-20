/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Category.AlgCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.ConcreteCategory.ReflectsIso

/-!
# Forgetting algebra structure

The standard composite functor from algebras to semimodules retains the underlying map. The
forgetful functor from algebras to modules reflects isomorphisms
(`AlgCat.reflectsIsomorphisms_forget₂ModuleCat`).
-/

public section

open CategoryTheory

namespace AlgCat

universe u t

/-- The forgetful composite to semimodules acts by the original algebra homomorphism. -/
theorem forgetToSemimodule_map_apply {R : Type u} [CommRing R] {A B : AlgCat.{t} R}
    (f : A ⟶ B) (x : A) :
    (((forget₂ (AlgCat R) (ModuleCat R) ⋙ ModuleCat.equivalenceSemimoduleCat.functor).map f).hom
      x) = f.hom x := by
  rw [Functor.comp_map, AlgCat.forget₂_module_map, ModuleCat.equivalenceSemimoduleCat_map_hom,
    ModuleCat.hom_ofHom]
  exact AlgHom.toLinearMap_apply f.hom x

/-- The forgetful functor from algebras to modules reflects isomorphisms: a morphism of algebras
whose underlying linear map is an isomorphism is an isomorphism. -/
instance reflectsIsomorphisms_forget₂ModuleCat {R : Type u} [CommRing R] :
    (forget₂ (AlgCat.{t} R) (ModuleCat.{t} R)).ReflectsIsomorphisms :=
  reflectsIsomorphisms_forget₂ (AlgCat.{t} R) (ModuleCat.{t} R)

end AlgCat
