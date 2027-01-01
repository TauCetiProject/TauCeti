/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Basic
import TauCeti.CategoryTheory.ObjectProperty.Equivalence

/-!
# Relative resolutions under equivalences

Mathlib's `ObjectProperty.hasFiniteResolutionOfLength.map_exactFunctor` transports a
resolution along an exact functor. For an equivalence we can also reflect the existence
of a resolution of the same length. Taking the target to be an opposite category gives
a comparison of resolutions with coresolutions.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]

/-- Pulling an isomorphism-closed class back along an equivalence commutes with
taking the objects admitting a resolution of length `n` by that class. -/
@[simp]
theorem hasFiniteResolutionOfLength_inverseImage_equivalence
    (P : ObjectProperty D) [P.IsClosedUnderIsomorphisms] (e : C ≌ D) (n : ℕ) :
    (P.inverseImage e.functor).hasFiniteResolutionOfLength n =
      (P.hasFiniteResolutionOfLength n).inverseImage e.functor := by
  refine le_antisymm (hasFiniteResolutionOfLength.map_exactFunctor e.functor le_rfl) ?_
  have h : P ≤ (P.inverseImage e.functor).inverseImage e.inverse :=
    fun Y hY ↦ (P.prop_inverseImage_inverse_obj_iff e Y).mpr hY
  intro X hX
  exact ((P.inverseImage e.functor).hasFiniteResolutionOfLength n).prop_of_iso
    (e.unitIso.app X).symm
    (hasFiniteResolutionOfLength.map_exactFunctor e.inverse h (e.functor.obj X) hX)

end CategoryTheory.ObjectProperty
