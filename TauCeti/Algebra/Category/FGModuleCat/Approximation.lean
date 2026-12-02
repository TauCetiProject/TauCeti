/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.Minimal
public import TauCeti.CategoryTheory.ObjectProperty.Approximation

/-!
# Minimal approximations of finitely generated modules

An approximation whose approximating module has finite length restricts to a minimal
approximation on a direct summand, provided the subcategory is closed under retracts.
The original map factors through this restriction. This applies to finitely generated
modules over Artin algebras without any additional hypotheses on the subcategory.

The Fitting reductions are `ModuleCat.exists_retract_right_minimal` and
`ModuleCat.exists_retract_left_minimal`. Here the retracts are lifted to `FGModuleCat`
and the approximation property is preserved through the reduction.

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Section 1.
-/

public section

namespace FGModuleCat

open CategoryTheory

universe u v

variable {A : Type u} [Ring A]

/-- Lift a retract of the underlying module to finitely generated modules. -/
private def liftRetract {X : FGModuleCat.{v} A} {Y : ModuleCat.{v} A}
    (r : Retract Y X.obj) :
    Retract (⟨Y, (ModuleCat.isFG A).prop_of_retract r X.property⟩ : FGModuleCat.{v} A) X where
  i := ObjectProperty.homMk r.i
  r := ObjectProperty.homMk r.r
  retract := (ObjectProperty.ι _).map_injective r.retract

variable {P : ObjectProperty (FGModuleCat.{v} A)} [P.IsStableUnderRetracts]
  {X M : FGModuleCat.{v} A}

/-- A right approximation with finite-length source restricts to a minimal right
approximation on a direct summand. The original approximation factors through the restriction. -/
theorem exists_isRightApproximation_isRightMinimal {f : X ⟶ M}
    (hf : P.IsRightApproximation f) (hX : IsFiniteLength A X.obj) :
    ∃ (Y : FGModuleCat.{v} A) (r : Retract Y X),
      r.r ≫ r.i ≫ f = f ∧ P.IsRightApproximation (r.i ≫ f) ∧
        IsRightMinimal (r.i ≫ f) := by
  obtain ⟨Y, r, hr, hmin⟩ := ModuleCat.exists_retract_right_minimal f.hom hX
  let r' := liftRetract r
  have hr' : r'.r ≫ r'.i ≫ f = f := (ObjectProperty.ι _).map_injective hr
  refine ⟨_, r', hr', hf.of_factors (P.prop_of_retract r' hf.1) hr', ?_⟩
  intro b hb
  have : IsIso ((ObjectProperty.ι _).map b) :=
    hmin _ (congrArg (ObjectProperty.ι _).map hb)
  exact isIso_of_fully_faithful (ObjectProperty.ι _) b

/-- A left approximation with finite-length target corestricts to a minimal left
approximation on a direct summand. The original approximation factors through the corestriction. -/
theorem exists_isLeftApproximation_isLeftMinimal {f : M ⟶ X}
    (hf : P.IsLeftApproximation f) (hX : IsFiniteLength A X.obj) :
    ∃ (Y : FGModuleCat.{v} A) (r : Retract Y X),
      f ≫ r.r ≫ r.i = f ∧ P.IsLeftApproximation (f ≫ r.r) ∧
        IsLeftMinimal (f ≫ r.r) := by
  obtain ⟨Y, r, hr, hmin⟩ := ModuleCat.exists_retract_left_minimal f.hom hX
  let r' := liftRetract r
  have hr' : f ≫ r'.r ≫ r'.i = f := (ObjectProperty.ι _).map_injective hr
  refine ⟨_, r', hr', hf.of_factors (P.prop_of_retract r' hf.1)
    (by simpa only [Category.assoc] using hr'), ?_⟩
  intro b hb
  have : IsIso ((ObjectProperty.ι _).map b) :=
    hmin _ (congrArg (ObjectProperty.ι _).map hb)
  exact isIso_of_fully_faithful (ObjectProperty.ι _) b

end FGModuleCat
