/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Morphisms.Proper

/-!
# Finiteness from a surjective precomposition

A separated morphism locally of finite type is finite if its composite with a
surjective morphism is finite.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- A separated morphism locally of finite type is finite if its composite with a
surjective morphism is finite. -/
theorem IsFinite.of_comp_surjective {Y Z W : Scheme.{u}} (p : W ⟶ Y) (g : Y ⟶ Z)
    [Surjective p] [IsFinite (p ≫ g)] [IsSeparated g] [LocallyOfFiniteType g] : IsFinite g := by
  have : IsProper g := IsProper.of_comp_surjective p g
  have : LocallyQuasiFinite g := LocallyQuasiFinite.of_finite_preimage_singleton g fun z ↦ by
    refine ((p ≫ g).finite_preimage_singleton z).image p |>.subset ?_
    intro y hy
    obtain ⟨x, rfl⟩ := p.surjective y
    exact ⟨x, by simpa only [Set.mem_preimage, Scheme.Hom.comp_apply] using hy, rfl⟩
  exact IsFinite.of_isProper_of_locallyQuasiFinite g

end AlgebraicGeometry
