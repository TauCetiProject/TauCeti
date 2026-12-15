/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence
import TauCeti.CategoryTheory.Iso.HEq

/-!
# Extensionality and heterogeneous compatibility for equivalences of categories

This module provides an extensionality theorem `CategoryTheory.Equivalence.hext` for ordinary
equivalences of categories `C ≌ D` whose forward and inverse functors are equal and whose unit
and counit forward morphisms agree heterogeneously, together with heterogeneous compatibility
lemmas for units and counits along strictly commuting functors (`map_unitIso_inv_heq`,
`map_counitIso_inv_heq`, `map_counitIso_hom_heq_of_unit`, `map_unitIso_hom_heq_of_counit`).
-/

public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Equivalence

/-- Two equivalences of categories are equal when their forward and inverse functors agree and
the forward maps of their unit and counit isomorphisms agree heterogeneously. -/
theorem hext {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    {e₁ e₂ : C ≌ D} (hf : e₁.functor = e₂.functor) (hi : e₁.inverse = e₂.inverse)
    (hu : HEq e₁.unitIso.hom e₂.unitIso.hom)
    (hc : HEq e₁.counitIso.hom e₂.counitIso.hom) : e₁ = e₂ := by
  rcases e₁ with ⟨f₁, g₁, u₁, c₁, t₁⟩
  rcases e₂ with ⟨f₂, g₂, u₂, c₂, t₂⟩
  dsimp only at hf hi
  subst hf hi
  obtain rfl := Iso.ext (eq_of_heq hu)
  obtain rfl := Iso.ext (eq_of_heq hc)
  rfl

/-- Compatibility of unit inverse morphisms across equivalences linked by strictly commuting
functors `P` and `Q`, deduced from compatibility of the forward unit morphisms. -/
theorem map_unitIso_inv_heq {C₁ : Type u₁} {D₁ : Type u₂} {C₂ : Type u₃} {D₂ : Type u₄}
    [Category.{v₁} C₁] [Category.{v₂} D₁] [Category.{v₃} C₂] [Category.{v₄} D₂]
    (e₁ : C₁ ≌ D₁) (e₂ : C₂ ≌ D₂) (P : C₁ ⥤ C₂) (Q : D₁ ⥤ D₂)
    (hfun : e₁.functor ⋙ Q = P ⋙ e₂.functor)
    (hinv : e₁.inverse ⋙ P = Q ⋙ e₂.inverse)
    {X : C₁}
    (hunit : P.map (e₁.unitIso.hom.app X) ≍ e₂.unitIso.hom.app (P.obj X)) :
    P.map (e₁.unitIso.inv.app X) ≍ e₂.unitIso.inv.app (P.obj X) := by
  have hy : P.obj (e₁.inverse.obj (e₁.functor.obj X)) =
      e₂.inverse.obj (e₂.functor.obj (P.obj X)) :=
    (Functor.congr_obj hinv _).trans (congrArg e₂.inverse.obj (Functor.congr_obj hfun X))
  exact Iso.inv_heq_of_hom_heq (I := Unit) (D := fun _ => C₂) (i := ()) (j := ())
    (P.mapIso (e₁.unitIso.app X)) (e₂.unitIso.app (P.obj X)) rfl
    HEq.rfl (heq_of_eq hy) hunit

/-- Compatibility of counit inverse morphisms across equivalences linked by strictly commuting
functors `P` and `Q`, deduced from compatibility of the forward counit morphisms. -/
theorem map_counitIso_inv_heq {C₁ : Type u₁} {D₁ : Type u₂} {C₂ : Type u₃} {D₂ : Type u₄}
    [Category.{v₁} C₁] [Category.{v₂} D₁] [Category.{v₃} C₂] [Category.{v₄} D₂]
    (e₁ : C₁ ≌ D₁) (e₂ : C₂ ≌ D₂) (P : C₁ ⥤ C₂) (Q : D₁ ⥤ D₂)
    (hfun : e₁.functor ⋙ Q = P ⋙ e₂.functor)
    (hinv : e₁.inverse ⋙ P = Q ⋙ e₂.inverse)
    {Y : D₁}
    (hcounit : Q.map (e₁.counitIso.hom.app Y) ≍ e₂.counitIso.hom.app (Q.obj Y)) :
    Q.map (e₁.counitIso.inv.app Y) ≍ e₂.counitIso.inv.app (Q.obj Y) := by
  have hx : Q.obj (e₁.functor.obj (e₁.inverse.obj Y)) =
      e₂.functor.obj (e₂.inverse.obj (Q.obj Y)) :=
    (Functor.congr_obj hfun _).trans (congrArg e₂.functor.obj (Functor.congr_obj hinv Y))
  exact Iso.inv_heq_of_hom_heq (I := Unit) (D := fun _ => D₂) (i := ()) (j := ())
    (Q.mapIso (e₁.counitIso.app Y)) (e₂.counitIso.app (Q.obj Y)) rfl
    (heq_of_eq hx) HEq.rfl hcounit

/-- Compatibility of forward counit morphisms across equivalences linked by strictly commuting
functors `P` and `Q`, deduced from compatibility of the forward unit morphisms. -/
theorem map_counitIso_hom_heq_of_unit
    {C₁ : Type u₁} {D₁ : Type u₂} {C₂ : Type u₃} {D₂ : Type u₄}
    [Category.{v₁} C₁] [Category.{v₂} D₁] [Category.{v₃} C₂] [Category.{v₄} D₂]
    (e₁ : C₁ ≌ D₁) (e₂ : C₂ ≌ D₂) (P : C₁ ⥤ C₂) (Q : D₁ ⥤ D₂)
    (hfun : e₁.functor ⋙ Q = P ⋙ e₂.functor)
    (hinv : e₁.inverse ⋙ P = Q ⋙ e₂.inverse)
    (hunit : ∀ X : C₁, P.map (e₁.unitIso.hom.app X) ≍ e₂.unitIso.hom.app (P.obj X))
    (Y : D₁) :
    Q.map (e₁.counitIso.hom.app Y) ≍ e₂.counitIso.hom.app (Q.obj Y) := by
  have hs : P.obj (e₁.inverse.obj Y) = e₂.inverse.obj (Q.obj Y) := Functor.congr_obj hinv Y
  have hdom : Q.obj (e₁.functor.obj (e₁.inverse.obj Y)) =
      e₂.functor.obj (e₂.inverse.obj (Q.obj Y)) :=
    (Functor.congr_obj hfun _).trans (congrArg e₂.functor.obj hs)
  let εQ : e₂.functor.obj (e₂.inverse.obj (Q.obj Y)) ⟶ Q.obj Y :=
    eqToHom hdom.symm ≫ Q.map (e₁.counitIso.hom.app Y)
  have htri : P.map (e₁.unitIso.hom.app (e₁.inverse.obj Y)) ≫
      P.map (e₁.inverse.map (e₁.counitIso.hom.app Y)) =
      𝟙 (P.obj (e₁.inverse.obj Y)) := by
    simp [← P.map_comp, e₁.unit_inverse_comp]
  have hs' : P.obj (e₁.inverse.obj (e₁.functor.obj (e₁.inverse.obj Y))) =
      e₂.inverse.obj (e₂.functor.obj (e₂.inverse.obj (Q.obj Y))) :=
    (Functor.congr_obj hinv _).trans (congrArg e₂.inverse.obj hdom)
  have hmap : P.map (e₁.inverse.map (e₁.counitIso.hom.app Y)) =
      eqToHom hs' ≫ e₂.inverse.map εQ ≫ eqToHom hs.symm := by
    have hnat := Functor.congr_hom hinv (e₁.counitIso.hom.app Y)
    dsimp only [Functor.comp_map] at hnat
    have hq : Q.map (e₁.counitIso.hom.app Y) = eqToHom hdom ≫ εQ := by simp [εQ]
    rw [hnat, hq, e₂.inverse.map_comp, eqToHom_map]
    simp [Category.assoc]
  have hu : P.map (e₁.unitIso.hom.app (e₁.inverse.obj Y)) =
      eqToHom hs ≫ e₂.unitIso.hom.app (e₂.inverse.obj (Q.obj Y)) ≫ eqToHom hs'.symm :=
    (conj_eqToHom_iff_heq' _ _ hs hs'.symm).mpr
      ((hunit (e₁.inverse.obj Y)).trans (by rw [hs]))
  have hcancel : e₂.unitIso.hom.app (e₂.inverse.obj (Q.obj Y)) ≫ e₂.inverse.map εQ =
      𝟙 (e₂.inverse.obj (Q.obj Y)) := by
    rw [hu, hmap] at htri
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at htri
    simpa [Category.assoc] using congrArg (eqToHom hs.symm ≫ · ≫ eqToHom hs) htri
  have heq : εQ = e₂.counitIso.hom.app (Q.obj Y) := by
    apply e₂.inverse.map_injective
    apply (cancel_epi (e₂.unitIso.hom.app (e₂.inverse.obj (Q.obj Y)))).mp
    exact hcancel.trans (e₂.unit_inverse_comp (Q.obj Y)).symm
  exact (conj_eqToHom_iff_heq' _ _ hdom rfl).mp (by dsimp only [εQ] at heq; rw [← heq]; simp)

/-- Compatibility of forward unit morphisms across equivalences linked by strictly commuting
functors `P` and `Q`, deduced from compatibility of the forward counit morphisms. -/
theorem map_unitIso_hom_heq_of_counit
    {C₁ : Type u₁} {D₁ : Type u₂} {C₂ : Type u₃} {D₂ : Type u₄}
    [Category.{v₁} C₁] [Category.{v₂} D₁] [Category.{v₃} C₂] [Category.{v₄} D₂]
    (e₁ : C₁ ≌ D₁) (e₂ : C₂ ≌ D₂) (P : C₁ ⥤ C₂) (Q : D₁ ⥤ D₂)
    (hfun : e₁.functor ⋙ Q = P ⋙ e₂.functor)
    (hinv : e₁.inverse ⋙ P = Q ⋙ e₂.inverse)
    (hcounit : ∀ Y : D₁,
      Q.map (e₁.counitIso.hom.app Y) ≍ e₂.counitIso.hom.app (Q.obj Y))
    (X : C₁) :
    P.map (e₁.unitIso.hom.app X) ≍ e₂.unitIso.hom.app (P.obj X) := by
  have hunit_symm : ∀ Y : D₁,
      Q.map (e₁.symm.unitIso.hom.app Y) ≍ e₂.symm.unitIso.hom.app (Q.obj Y) := fun Y =>
    map_counitIso_inv_heq e₁ e₂ P Q hfun hinv (hcounit Y)
  have hinv_unit := map_counitIso_hom_heq_of_unit e₁.symm e₂.symm Q P hinv hfun hunit_symm X
  have hy : P.obj (e₁.inverse.obj (e₁.functor.obj X)) =
      e₂.inverse.obj (e₂.functor.obj (P.obj X)) :=
    (Functor.congr_obj hinv _).trans (congrArg e₂.inverse.obj (Functor.congr_obj hfun X))
  exact Iso.inv_heq_of_hom_heq (I := Unit) (D := fun _ => C₂) (i := ()) (j := ())
    (P.mapIso (e₁.unitIso.app X)).symm (e₂.unitIso.app (P.obj X)).symm rfl
    (heq_of_eq hy) HEq.rfl hinv_unit

end CategoryTheory.Equivalence
