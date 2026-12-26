/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.LocalizingClosure
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
import TauCeti.Algebra.Homology.DerivedCategory.LocalizingGenerator

/-!
# The regular module generates the derived category under coproducts

The localizing closure of the regular module in degree zero is the whole unbounded derived
category of modules, for any ring and any choice of the small-Hom derived category. This is the case
of modules of `DerivedCategory.localizingClosure_map_singleFunctor_eq_top_of_isSeparating`, since
the regular module is a separator.

This is the localizing generation statement for the affine derived category, associated with
the affine case of Stacks, Theorem 36.15.3 (Tag 09IS).
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti

variable (R : Type u) [Ring R] [HasDerivedCategory.{u} (ModuleCat.{u} R)]

/-- The localizing closure of the regular `R`-module in degree zero is the whole unbounded
derived category, for every chosen model with Hom types in the universe of `R`. -/
theorem localizingClosure_singleton_ring_eq_top :
    (ObjectProperty.singleton ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
      (ModuleCat.of R R))).localizingClosure = ⊤ := by
  refine top_unique ?_
  rw [← DerivedCategory.localizingClosure_map_singleFunctor_eq_top_of_isSeparating
    (ModuleCat.isSeparator.{u} R)]
  refine ObjectProperty.localizingClosure_le ?_
  rw [ObjectProperty.map_le_iff, ObjectProperty.singleton_le_iff]
  exact ObjectProperty.prop_of_iso _ (Shrink.linearEquiv.{u} R R).symm.toModuleIso
    (ObjectProperty.le_localizingClosure _ _ ((ObjectProperty.singleton_iff _ _).2 rfl))

end TauCeti
