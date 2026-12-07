/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import TauCeti.CategoryTheory.EqToHom

/-!
# Transporting morphism properties along functor retractions

These lemmas transfer membership in an arbitrary `MorphismProperty` along functors whose
composite is the identity, including formulas stated up to heterogeneous equality of boundary
objects. They allow generation and factorization arguments to use explicit categorical models
without unfolding object identifications.
-/

public section

namespace CategoryTheory.MorphismProperty

/-- Transport membership in a morphism property back along a functor retraction, allowing equal
boundary objects. -/
theorem map_of_heq_of_comp_eq_id {C D : Type*} [Category* C] [Category* D]
    (W : MorphismProperty D)
    (F : C ⥤ D) (G : D ⥤ C) (hcomp : G ⋙ F = 𝟭 D)
    {p q : D} {α : p ⟶ q} (hα : W α)
    {X Y : C} {h : X ⟶ Y} (hX : G.obj p = X) (hY : G.obj q = Y) (hf : G.map α ≍ h) :
    W (F.map h) := by
  have hF : F.map h ≍ α :=
    (Functor.map_heq F hX.symm hY.symm hf.symm).trans (Functor.hcongr_hom hcomp α)
  have hp : p = F.obj X := (Functor.congr_obj hcomp p).symm.trans (congrArg F.obj hX)
  have hq : q = F.obj Y := (Functor.congr_obj hcomp q).symm.trans (congrArg F.obj hY)
  exact W.of_eq hα hp hq ((conj_eqToHom_iff_heq _ _ hp.symm hq.symm).mpr hF)

/-- A functor retraction reflects membership in any morphism property. -/
theorem of_comp_eq_id {C D : Type*} [Category* C] [Category* D]
    (W : MorphismProperty D)
    (F : C ⥤ D) (G : D ⥤ C) (hcomp : G ⋙ F = 𝟭 D)
    {p q : D} {α : p ⟶ q} (hα : W (F.map (G.map α))) : W α :=
  W.of_eq hα (Functor.congr_obj hcomp p) (Functor.congr_obj hcomp q)
    ((conj_eqToHom_iff_heq _ _ (Functor.congr_obj hcomp p).symm
      (Functor.congr_obj hcomp q).symm).mpr (Functor.hcongr_hom hcomp α).symm)

end CategoryTheory.MorphismProperty
