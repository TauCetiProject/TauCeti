/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Orthogonal
public import Mathlib.CategoryTheory.Abelian.OrthogonalClosed
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.ObjectProperty.OrthogonalLimits

/-!
# Serre classes from projective and injective families

The right orthogonal of a family of projective objects in an abelian category is a Serre class.
Projectivity allows maps from the family to lift along epimorphisms, giving closure under quotients.
Dually, the left orthogonal of a family of injectives is a Serre class, since maps into the
family extend along monomorphisms, giving closure under subobjects.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

/-- The right orthogonal of a family of projective objects is a Serre class. -/
instance {C : Type*} [Category* C] [Abelian C] {ι : Type*}
    (P : ι → C) [∀ j, Projective (P j)] :
    (ObjectProperty.ofObj P).rightOrthogonal.IsSerreClass where
  prop_of_epi e _ h := by
    refine (rightOrthogonal_ofObj_iff P _).2 fun j f ↦ ?_
    obtain ⟨g, hg⟩ := Projective.factors f e
    rw [← hg, (rightOrthogonal_ofObj_iff P _).1 h j g, zero_comp]

/-- The left orthogonal of an injective family in an abelian category is a Serre class. -/
instance {C : Type*} [Category* C] [Abelian C] {J : Type*}
    (E : J → C) [∀ j, Injective (E j)] :
    (ObjectProperty.ofObj E).leftOrthogonal.IsSerreClass where
  prop_of_mono m _ h := by
    refine (leftOrthogonal_ofObj_iff E _).2 fun j f ↦ ?_
    obtain ⟨g, hg⟩ := Injective.factors f m
    rw [← hg, (leftOrthogonal_ofObj_iff E _).1 h j g, comp_zero]

end TauCeti
