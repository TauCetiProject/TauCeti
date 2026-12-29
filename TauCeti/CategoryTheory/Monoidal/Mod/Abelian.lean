/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Preadditive
public import Mathlib.CategoryTheory.Abelian.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Limits
public import TauCeti.CategoryTheory.Monoidal.Mod.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

/-!
# Abelian categories of internal modules

The module forgetful functor reflects isomorphisms and preserves the finite limits and
colimits in the coimage–image comparison.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction

namespace CategoryTheory.Mod

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
  [MonoidalLeftAction C D] {A : C} [MonObj A]

/-- Modules in an abelian category are abelian when the acting monoid induces an additive,
finite-colimit-preserving functor. -/
@[instance_reducible, expose]
noncomputable def abelianOfPreservesFiniteColimits [Abelian D] [(actionLeft D A).Additive]
    [PreservesFiniteColimits (actionLeft D A)] : Abelian (Mod D A) := by
  let F := forget (D := D) A
  letI : HasFiniteLimits (Mod D A) := ⟨fun _ _ ↦ inferInstance⟩
  letI : HasFiniteColimits (Mod D A) := ⟨fun _ _ ↦ inferInstance⟩
  letI : PreservesFiniteLimits F := ⟨fun _ _ ↦ inferInstance⟩
  letI : PreservesFiniteColimits F := ⟨fun _ _ ↦ inferInstance⟩
  have (M N : Mod D A) (f : M ⟶ N) : IsIso (Abelian.coimageImageComparison f) := by
    have : IsIso (F.map (Abelian.coimageImageComparison f)) :=
      (Arrow.isIso_iff_isIso_of_isIso
        (Abelian.PreservesCoimageImageComparison.iso F f).hom).mpr inferInstance
    exact isIso_of_reflects_iso _ F
  exact Abelian.ofCoimageImageComparisonIsIso

end CategoryTheory.Mod
