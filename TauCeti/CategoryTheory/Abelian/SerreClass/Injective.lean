/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import TauCeti.CategoryTheory.ObjectProperty.OfObj

import Mathlib.CategoryTheory.Abelian.OrthogonalClosed
import Mathlib.CategoryTheory.ObjectProperty.OrthogonalLimits

/-!
# Serre classes from families of injectives

Left orthogonality to injectives passes to subobjects by extension of morphisms.
Together with closure under quotients and extensions this gives a Serre class.
For injective hulls of simple modules it describes support away from those simples.
-/

public section

open CategoryTheory

namespace TauCeti

/-- The left orthogonal of an injective family in an abelian category is a Serre class. -/
instance {C : Type*} [Category* C] [Abelian C] {J : Type*}
    (E : J → C) [∀ j, Injective (E j)] :
    (ObjectProperty.ofObj E).leftOrthogonal.IsSerreClass where
  prop_of_mono m _ h := by
    refine (leftOrthogonal_ofObj_iff E _).2 fun j f ↦ ?_
    obtain ⟨g, hg⟩ := Injective.factors f m
    rw [← hg, (leftOrthogonal_ofObj_iff E _).1 h j g, Limits.comp_zero]

end TauCeti
