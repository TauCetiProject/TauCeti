/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.OfCommRing

/-!
# The functional on sections given by a morphism to the unit

Let `R` be a presheaf of commutative rings on a category and `M` a presheaf of `R`-modules. A
morphism `φ : M ⟶ R` acts on the sections of `M` over an object `X` as a linear functional
`M(X) → R(X)`. This file records it as an element of `Module.Dual (R.obj X) (M.obj X)`, so that
constructions for linear functionals on modules over a commutative ring apply to `φ`.

## Main declarations

* `PresheafOfModulesOfCommRing.sectionsFunctional φ X`: the linear functional on `M(X)` given by
  `φ`. It commutes with restriction (`sectionsFunctional_map`) and with composition in `M`
  (`sectionsFunctional_comp`).

Adapted from Richard Eager's unpublished Lean formalization of Grassmannians
(`Grassmannians.GeometricTechnique.SheafKoszul`), where the functional is defined for sheaves of
modules on a scheme.
-/

public section

open CategoryTheory

universe u v w

noncomputable section

namespace PresheafOfModulesOfCommRing

variable {C : Type v} [Category.{w} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  {M N : PresheafOfModulesOfCommRing.{u} R}

/-- The linear functional on the sections of `M` over `X` given by a morphism `φ` from `M` to the
unit presheaf of modules. Its values are elements of the commutative ring `R(X)`. -/
def sectionsFunctional (φ : M ⟶ unit R) (X : Cᵒᵖ) : Module.Dual (R.obj X) (M.obj X) :=
  (φ.app' X).hom

/-- The functional `sectionsFunctional φ X` is the linear map underlying the component of `φ` at
`X`. -/
lemma sectionsFunctional_def (φ : M ⟶ unit R) (X : Cᵒᵖ) :
    sectionsFunctional φ X = (φ.app' X).hom :=
  (rfl)

/-- The functional `sectionsFunctional φ X` is the action of `φ` on sections over `X`. -/
@[simp]
lemma sectionsFunctional_apply (φ : M ⟶ unit R) (X : Cᵒᵖ) (m : M.obj X) :
    sectionsFunctional φ X m = φ.app' X m :=
  (rfl)

/-- The functionals `sectionsFunctional φ X` commute with restriction. -/
lemma sectionsFunctional_map (φ : M ⟶ unit R) {X Y : Cᵒᵖ} (f : X ⟶ Y) (m : M.obj X) :
    sectionsFunctional φ Y (M.map f m) = R.map f (sectionsFunctional φ X m) :=
  naturality_apply φ f m

/-- The functional of a composite `g ≫ ψ` is the functional of `ψ` after `g`. -/
@[simp]
lemma sectionsFunctional_comp (g : M ⟶ N) (ψ : N ⟶ unit R) (X : Cᵒᵖ) :
    sectionsFunctional (g ≫ ψ) X = sectionsFunctional ψ X ∘ₗ (g.app' X).hom :=
  (rfl)

end PresheafOfModulesOfCommRing
