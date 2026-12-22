/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Minimal
public import TauCeti.CategoryTheory.ObjectProperty.Approximation

/-!
# Minimal approximations of finitely generated modules

An approximation whose approximating module has finite length restricts to a minimal
approximation on a direct summand, provided the subcategory is closed under retracts.
The original map factors through this restriction. Over an Artin algebra every finitely
generated module has finite length. The subcategory is still assumed closed under retracts.

The Fitting reductions `FGModuleCat.exists_retract_right_minimal` and
`FGModuleCat.exists_retract_left_minimal` supply the summands.

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Section 1.
-/

public section

namespace FGModuleCat

open CategoryTheory TauCeti

universe u v

variable {A : Type u} [Ring A] {P : ObjectProperty (FGModuleCat.{v} A)}
  [P.IsStableUnderRetracts] {X M : FGModuleCat.{v} A}

/-- A right approximation with finite-length source restricts to a minimal right
approximation on a direct summand. The original approximation factors through the restriction. -/
theorem exists_isRightApproximation_isRightMinimal {f : X ⟶ M}
    (hf : P.IsRightApproximation f) (hX : IsFiniteLength A X.obj) :
    ∃ (Y : FGModuleCat.{v} A) (r : Retract Y X),
      r.r ≫ r.i ≫ f = f ∧ P.IsRightApproximation (r.i ≫ f) ∧
        IsRightMinimal (r.i ≫ f) := by
  obtain ⟨Y, r, hr, hmin⟩ := exists_retract_right_minimal f hX
  exact ⟨Y, r, hr, hf.of_factors (P.prop_of_retract r hf.prop) hr, hmin⟩

/-- A left approximation with finite-length target corestricts to a minimal left
approximation on a direct summand. The original approximation factors through the corestriction. -/
theorem exists_isLeftApproximation_isLeftMinimal {f : M ⟶ X}
    (hf : P.IsLeftApproximation f) (hX : IsFiniteLength A X.obj) :
    ∃ (Y : FGModuleCat.{v} A) (r : Retract Y X),
      f ≫ r.r ≫ r.i = f ∧ P.IsLeftApproximation (f ≫ r.r) ∧
        IsLeftMinimal (f ≫ r.r) := by
  obtain ⟨Y, r, hr, hmin⟩ := exists_retract_left_minimal f hX
  exact ⟨Y, r, hr, hf.of_factors (P.prop_of_retract r hf.prop)
    (by simpa only [Category.assoc] using hr), hmin⟩

end FGModuleCat
