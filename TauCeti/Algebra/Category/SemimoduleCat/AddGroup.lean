/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Semi
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape

import TauCeti.Algebra.Category.SemimoduleCat.Basic
import TauCeti.Algebra.Module.LinearMap.AddUnits

/-!
# Semimodules whose underlying additive monoid is a group

The modules over a semiring `A` whose underlying additive monoid is a group form a full subcategory
of `SemimoduleCat A` that is closed under all limits and colimits.

The closure statements hold for diagrams of every shape and size, without assuming that the
category of `A`-modules has limits or colimits. They follow from the fact that `M` is a group
exactly when its identity map has an additive inverse, which can be tested on a limit cone or on
a colimit cocone.

## Main definitions

* `SemimoduleCat.isAddGroup A`: the property of an `A`-module that all its elements have additive
  inverses.

## Main results

* `SemimoduleCat.isAddGroup_iff_isAddUnit_id`: the property holds for `M` exactly when the identity
  of `M` has an additive inverse.
* `SemimoduleCat.isAddGroup` is closed under limits and colimits of every shape.

## References

* B. Toën, M. Vaquié, *Au-dessous de Spec ℤ*, J. K-Theory 3 (2009), 437–500, proof of
  Proposition 3.3.
-/

public section

open CategoryTheory

universe v u

variable (A : Type u) [Semiring A]

namespace SemimoduleCat

/-- The property of an `A`-module that its underlying additive monoid is a group, that is, that
all its elements have additive inverses. -/
def isAddGroup : ObjectProperty (SemimoduleCat.{v} A) :=
  fun M ↦ ∀ m : M, IsAddUnit m

variable {A}

@[simp]
theorem isAddGroup_iff {M : SemimoduleCat.{v} A} : isAddGroup A M ↔ ∀ m : M, IsAddUnit m :=
  Iff.rfl

/-- The underlying monoid of `M` is a group exactly when the identity of `M` has an additive
inverse. -/
theorem isAddGroup_iff_isAddUnit_id {M : SemimoduleCat.{v} A} :
    isAddGroup A M ↔ IsAddUnit (LinearMap.id : M →ₗ[A] M) :=
  (LinearMap.isAddUnit_iff (f := (LinearMap.id : M →ₗ[A] M))).symm

/-- Every morphism to a module whose underlying monoid is a group has an additive inverse. -/
private theorem exists_add_eq_zero_of_target {M N : SemimoduleCat.{v} A} (hN : isAddGroup A N)
    (f : M ⟶ N) : ∃ g : M ⟶ N, f + g = 0 := by
  obtain ⟨g, hg⟩ := (LinearMap.isAddUnit_iff.mpr fun m ↦ hN (f.hom m)).exists_neg
  exact ⟨ofHom g, hom_ext hg⟩

/-- Every morphism from a module whose underlying monoid is a group has an additive inverse. -/
private theorem exists_add_eq_zero_of_source {M N : SemimoduleCat.{v} A} (hM : isAddGroup A M)
    (f : M ⟶ N) : ∃ g : M ⟶ N, f + g = 0 := by
  obtain ⟨g, hg⟩ := (LinearMap.isAddUnit_iff.mpr fun m ↦ (hM m).map f.hom).exists_neg
  exact ⟨ofHom g, hom_ext hg⟩

/-- An endomorphism `n` with `𝟙 M + n = 0` shows that the underlying monoid of `M` is a group. -/
private theorem isAddGroup_of_id_add_eq_zero {M : SemimoduleCat.{v} A} (n : M ⟶ M)
    (h : 𝟙 M + n = 0) : isAddGroup A M :=
  isAddGroup_iff_isAddUnit_id.mpr (.of_add_eq_zero n.hom congr(Hom.hom $h))

variable (J : Type*) [Category* J]

/-- **Modules whose underlying monoid is a group are closed under limits**, of every shape. -/
instance : (isAddGroup.{v} A).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro M ⟨p⟩
    -- The additive inverses `g j` of the projections form a cone, and the endomorphism `n` of `M`
    -- that they induce is an additive inverse of the identity.
    choose g hg using fun j ↦ exists_add_eq_zero_of_target (p.prop_diag_obj j) (p.π.app j)
    have naturality {i j : J} (f : i ⟶ j) : g j = g i ≫ p.diag.map f := by
      refine left_neg_eq_right_neg ((add_comm _ _).trans (hg j)) ?_
      rw [← p.w f, ← add_comp, hg, Limits.zero_comp]
    let n : M ⟶ M := p.isLimit.lift ⟨M, { app := g, naturality _ _ f := by simp [naturality f] }⟩
    have hn (j : J) : n ≫ p.π.app j = g j := p.isLimit.fac _ j
    refine isAddGroup_of_id_add_eq_zero n (p.isLimit.hom_ext fun j ↦ ?_)
    exact (add_comp _ _ _).trans <| by rw [Category.id_comp, hn, hg, Limits.zero_comp]

/-- **Modules whose underlying monoid is a group are closed under colimits**, of every shape. -/
instance : (isAddGroup.{v} A).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro M ⟨p⟩
    -- Dually to the case of limits.
    choose g hg using fun j ↦ exists_add_eq_zero_of_source (p.prop_diag_obj j) (p.ι.app j)
    have naturality {i j : J} (f : i ⟶ j) : g i = p.diag.map f ≫ g j := by
      refine left_neg_eq_right_neg ((add_comm _ _).trans (hg i)) ?_
      rw [← p.w f, ← comp_add, hg, Limits.comp_zero]
    let n : M ⟶ M := p.isColimit.desc ⟨M, { app := g, naturality _ _ f := by simp [naturality f] }⟩
    have hn (j : J) : p.ι.app j ≫ n = g j := p.isColimit.fac _ j
    refine isAddGroup_of_id_add_eq_zero n (p.isColimit.hom_ext fun j ↦ ?_)
    exact (comp_add _ _ _).trans <| by rw [Category.comp_id, hn, hg, Limits.comp_zero]

end SemimoduleCat
