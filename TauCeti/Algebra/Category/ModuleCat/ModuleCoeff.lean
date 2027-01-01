/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Basic

/-!
# Coefficient maps induced by a map of functors to the source of the coefficients

Let `β : φ ⋙ ψ ⟶ ψ'` compare functors to a category `D`, and let `F : D ⥤ ModuleCat R`. Then `β`
induces the map `(associator φ ψ F).inv ≫ whiskerRight β F` of module-valued coefficient functors.
This file says how the coefficient maps of `TauCeti.Algebra.Category.ModuleCat.Basic` treat such a
map: forgetting to abelian groups, or applying a functor of modules `Q` first, gives the map that
`β` induces for the composite functor on `D`. The two sides differ in the bracketing of the
composite functors only.

## Main results

* `CategoryTheory.Functor.moduleCoeffMap_associator_inv_comp_whiskerRight`: forgetting to abelian
  groups.
* `CategoryTheory.Functor.whiskerModuleCoeff_associator_inv_comp_whiskerRight`: applying a functor
  of modules.
-/

public section

open CategoryTheory

universe w v v' v'' u u' u''

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {D : Type u''} [Category.{v''} D] {R S : Type*} [Ring R] [Ring S]
  {φ : C' ⥤ C} {ψ : C ⥤ D} {ψ' : C' ⥤ D}

/-- The coefficient map that `β : φ ⋙ ψ ⟶ ψ'` induces for `F : D ⥤ ModuleCat R` is the map it
induces for the underlying functor `moduleCoeff F` to abelian groups. -/
lemma moduleCoeffMap_associator_inv_comp_whiskerRight (F : D ⥤ ModuleCat.{w} R)
    (β : φ ⋙ ψ ⟶ ψ') :
    moduleCoeffMap ((Functor.associator φ ψ F).inv ≫ whiskerRight β F) =
      (Functor.associator φ ψ (moduleCoeff F)).inv ≫ whiskerRight β (moduleCoeff F) := by
  ext A x
  simp

/-- Applying a functor of modules `Q` to the map that `β : φ ⋙ ψ ⟶ ψ'` induces for
`F : D ⥤ ModuleCat R` gives the coefficient map that `β` induces for `F ⋙ Q`. -/
lemma whiskerModuleCoeff_associator_inv_comp_whiskerRight (F : D ⥤ ModuleCat.{w} R)
    (Q : ModuleCat.{w} R ⥤ ModuleCat.{w} S) (β : φ ⋙ ψ ⟶ ψ') :
    whiskerModuleCoeff Q ((Functor.associator φ ψ F).inv ≫ whiskerRight β F) =
      moduleCoeffMap ((Functor.associator φ ψ (F ⋙ Q)).inv ≫ whiskerRight β (F ⋙ Q)) := by
  ext A x
  simp

end CategoryTheory.Functor
