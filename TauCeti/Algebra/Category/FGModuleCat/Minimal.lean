/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.Minimal
import TauCeti.CategoryTheory.ObjectProperty.Retract

/-!
# Minimal reductions of maps of finitely generated modules

A map with finite-length source restricts to a right minimal map on a direct summand.
Dually, a map with finite-length target corestricts to a left minimal map on a direct summand.
The original map factors through the reduced map in each case.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), Chapter I, Section 2, Theorems 2.2 and 2.4.
-/

public section

namespace FGModuleCat

open CategoryTheory TauCeti

universe u v

variable {A : Type u} [Ring A] {X M : FGModuleCat.{v} A}

/-- A map from a finite-length module restricts to a right minimal map on a summand
through which the original map factors. -/
theorem exists_retract_right_minimal (f : X ⟶ M) (hX : IsFiniteLength A X.obj) :
    ∃ (Y : FGModuleCat.{v} A) (s : Retract Y X),
      s.r ≫ s.i ≫ f = f ∧ IsRightMinimal (s.i ≫ f) := by
  obtain ⟨Y, r, hr, hmin⟩ := ModuleCat.exists_retract_right_minimal f.hom hX
  let s := (ModuleCat.isFG A).liftRetract (X := X) r
    ((ModuleCat.isFG A).prop_of_retract r X.property)
  refine ⟨_, s, ObjectProperty.hom_ext _ ?_, (ObjectProperty.ι _).isRightMinimal_of_map _ ?_⟩
  · simpa [s] using hr
  · simpa [s] using hmin

/-- A map to a finite-length module corestricts to a left minimal map on a summand
through which the original map factors. -/
theorem exists_retract_left_minimal (f : M ⟶ X) (hX : IsFiniteLength A X.obj) :
    ∃ (Y : FGModuleCat.{v} A) (s : Retract Y X),
      f ≫ s.r ≫ s.i = f ∧ IsLeftMinimal (f ≫ s.r) := by
  obtain ⟨Y, r, hr, hmin⟩ := ModuleCat.exists_retract_left_minimal f.hom hX
  let s := (ModuleCat.isFG A).liftRetract (X := X) r
    ((ModuleCat.isFG A).prop_of_retract r X.property)
  refine ⟨_, s, ObjectProperty.hom_ext _ ?_, (ObjectProperty.ι _).isLeftMinimal_of_map _ ?_⟩
  · simpa [s] using hr
  · simpa [s] using hmin

end FGModuleCat
