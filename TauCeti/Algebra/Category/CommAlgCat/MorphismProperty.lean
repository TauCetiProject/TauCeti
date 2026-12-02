/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.RingTheory.RingHom.FinitePresentation

import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits

/-!
# Finitely presented morphisms of affine test objects

On the opposite category `(CommAlgCat R)ᵒᵖ` of commutative `R`-algebras, the morphisms whose
algebra map is of finite presentation form a multiplicative morphism property that is stable under
base change: pullbacks in `(CommAlgCat R)ᵒᵖ` are pushouts of algebras, which the forgetful functor
to commutative rings preserves.

## Main declarations

* `TauCeti.CommAlgCat.toRingHom_unop_comp`: the ring map of a composite of affine arrows.
* `TauCeti.CommAlgCat.finitePresentation`: the arrows with finitely presented algebra map.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti.CommAlgCat

variable (R : Type u) [CommRing R]

/-- The ring map of a composite `g ≫ f` in `(CommAlgCat R)ᵒᵖ` is the composite of the ring maps,
in the opposite order. -/
theorem toRingHom_unop_comp {R : Type u} [CommRing R] {X Y Z : (CommAlgCat.{u} R)ᵒᵖ} (g : X ⟶ Y)
    (f : Y ⟶ Z) :
    (g ≫ f).unop.hom.toRingHom = g.unop.hom.toRingHom.comp f.unop.hom.toRingHom := by
  simp only [unop_comp, CommAlgCat.hom_comp, AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom]

/-- The arrows of `(CommAlgCat R)ᵒᵖ` whose algebra map is of finite presentation. -/
def finitePresentation : MorphismProperty (CommAlgCat.{u} R)ᵒᵖ :=
  fun _ _ f ↦ f.unop.hom.toRingHom.FinitePresentation

variable {R}

@[simp]
theorem finitePresentation_iff {X Y : (CommAlgCat.{u} R)ᵒᵖ} (f : X ⟶ Y) :
    finitePresentation R f ↔ f.unop.hom.toRingHom.FinitePresentation :=
  Iff.rfl

instance : (finitePresentation R).IsStableUnderBaseChange where
  of_isPullback sq hg := by
    have hpo := sq.flip.unop.map (forget₂ (CommAlgCat.{u} R) CommRingCat.{u})
    simp only [CommAlgCat.forget₂_commRingCat_map] at hpo
    exact (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
      RingHom.finitePresentation_isStableUnderBaseChange).of_isPushout hpo.flip hg

instance : (finitePresentation R).IsMultiplicative where
  id_mem X := by
    rw [finitePresentation_iff, unop_id, CommAlgCat.hom_id]
    exact .of_bijective Function.bijective_id
  comp_mem g f hg hf := by
    rw [finitePresentation_iff, toRingHom_unop_comp]
    exact RingHom.finitePresentation_stableUnderComposition _ _ hf hg

end TauCeti.CommAlgCat
