/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Ring.Rat
import Mathlib.CategoryTheory.ObjectProperty.OrthogonalLimits
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.LocalizingGenerator
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal

/-!
# Checks for generation of the unbounded derived category by the regular module

The regular module in degrees `1` and `-1`, and the rational module over the integers in degree
zero, all lie in the localizing closure. Orthogonality to all shifts of the regular module
forces an object to be zero.
-/

open CategoryTheory Limits DerivedCategory TauCeti

universe u

section

variable (R : Type u) [Ring R] [HasDerivedCategory.{u} (ModuleCat.{u} R)]

example : (ObjectProperty.singleton ((singleFunctor (ModuleCat R) 0).obj
    (ModuleCat.of R R))).localizingClosure ((singleFunctor (ModuleCat R) 1).obj
      (ModuleCat.of R R)) := by
  exact (localizingClosure_singleton_ring_eq_top _).ge _ trivial

example : (ObjectProperty.singleton ((singleFunctor (ModuleCat R) 0).obj
    (ModuleCat.of R R))).localizingClosure ((singleFunctor (ModuleCat R) (-1)).obj
      (ModuleCat.of R R)) := by
  exact (localizingClosure_singleton_ring_eq_top _).ge _ trivial

example (E : DerivedCategory (ModuleCat.{u} R))
    (h : ∀ (n : ℤ) (f : ((singleFunctor (ModuleCat R) 0).obj (ModuleCat.of R R))⟦n⟧ ⟶ E),
      f = 0) : IsZero E := by
  let G := (singleFunctor (ModuleCat R) 0).obj (ModuleCat.of R R)
  let P := ((ObjectProperty.singleton E).shiftClosure ℤ).leftOrthogonal
  have hG : P G := (ObjectProperty.leftOrthogonal_shiftClosure_singleton_iff G E).2
    fun n ↦ (forall_shift_hom_eq_zero_iff G E (neg_add_cancel n)).1 (h (-n))
  have hP : (ObjectProperty.singleton G).localizingClosure ≤ P :=
    ObjectProperty.localizingClosure_le (ObjectProperty.singleton_le_iff.2 hG)
  rw [localizingClosure_singleton_ring_eq_top R] at hP
  have hE : P E := hP E trivial
  exact (IsZero.iff_id_eq_zero E).2
    (hE (𝟙 E) ⟨E, 0, ((shiftFunctorZero _ ℤ).app E).symm, by simp⟩)

end

example [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)] :
    (ObjectProperty.singleton ((singleFunctor (ModuleCat ℤ) 0).obj
      (ModuleCat.of ℤ ℤ))).localizingClosure ((singleFunctor (ModuleCat ℤ) 0).obj
        (ModuleCat.of ℤ ℚ)) := by
  exact (localizingClosure_singleton_ring_eq_top _).ge _ trivial
