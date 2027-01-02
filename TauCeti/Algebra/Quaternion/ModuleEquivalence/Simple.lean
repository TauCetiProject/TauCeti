/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import TauCeti.Algebra.Quaternion.Finite
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Simple quaternionic spaces

The simple objects in the category of complex spaces with a conjugate-linear operator of
square minus one are the spaces of complex dimension two, and they are all isomorphic.

## Main results

* `TauCeti.QuaternionicSpace.simple_iff_isSimpleModule`: a quaternionic space is simple exactly
  when its Hamilton module is simple.
* `TauCeti.QuaternionicSpace.simple_iff_finrank_eq_two`: a quaternionic space is simple exactly
  when its complex dimension is two.
* `TauCeti.QuaternionicSpace.nonempty_iso_of_simple`: two simple quaternionic spaces are
  isomorphic.

The functor `TauCeti.restrictHamilton` sends the Hamilton quaternions with left multiplication to
a simple quaternionic space.

## References

* `TauCeti.restrictHamilton` is the equivalence that transfers simplicity from Hamilton modules.
* Mathlib's `simple_iff_isSimpleModule'` identifies simple objects and simple modules.
-/

public section

open CategoryTheory Quaternion

universe u

namespace TauCeti

namespace QuaternionicSpace

variable (X : QuaternionicSpace.{u})

-- The two criteria are not `simp` lemmas: they have the same left side, so the caller chooses
-- between the Hamilton module and the complex dimension.
/-- A quaternionic space is simple exactly when its Hamilton module is simple. -/
theorem simple_iff_isSimpleModule : Simple X ↔ IsSimpleModule ℍ X.toHamiltonModule := by
  rw [← simple_iff_isSimpleModule', ← Simple.iff_of_iso X.restrictHamiltonIso]
  exact CategoryTheory.simple_obj_iff restrictHamilton X.toHamiltonModule

/-- The Hamilton quaternions with left multiplication form a simple quaternionic space. -/
instance : Simple (restrictHamilton.obj (ModuleCat.of ℍ ℍ)) :=
  CategoryTheory.simple_obj restrictHamilton (ModuleCat.of ℍ ℍ)

/-- A quaternionic space is simple exactly when its complex dimension is two. -/
theorem simple_iff_finrank_eq_two : Simple X ↔ Module.finrank ℂ X.space = 2 := by
  rw [simple_iff_isSimpleModule, isSimpleModule_iff_finrank_eq_one, finrank_space]
  omega

/-- Any two simple quaternionic spaces are isomorphic. -/
theorem nonempty_iso_of_simple (Y : QuaternionicSpace.{u}) [Simple X] [Simple Y] :
    Nonempty (X ≅ Y) := by
  have := X.simple_iff_isSimpleModule.mp ‹_›
  have := Y.simple_iff_isSimpleModule.mp ‹_›
  obtain ⟨e⟩ := IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule ℍ X.toHamiltonModule
    Y.toHamiltonModule
  exact ⟨X.restrictHamiltonIso.symm ≪≫ restrictHamilton.mapIso e.toModuleIso ≪≫
    Y.restrictHamiltonIso⟩

end QuaternionicSpace

end TauCeti
