/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Changing endpoints of extensions under exact functors

Transport by isomorphisms respects composition and commutes with exact functors.
Isomorphic exact functors give the same map on extensions after changing endpoints.

Adapted from the unpublished `KoszulLeftShiftTransport.lean` and `KoszulLeftProduct.lean`
by The Tau Ceti contributors (Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w w'
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D] {X X' Y Y' Z Z' : C}

/-- Conjugation of extensions cancels at the common endpoint of a Yoneda product. -/
theorem extAddEquivOfIso_comp (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z')
    {n m t : ℕ} (x : Ext.{w} X Y n) (y : Ext.{w} Y Z m) (h : n + m = t) :
    extAddEquivOfIso a c t (x.comp y h) =
      (extAddEquivOfIso a b n x).comp (extAddEquivOfIso b c m y) h := by
  simp only [extAddEquivOfIso_apply, Ext.comp_assoc_of_first_deg_zero,
    Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]

/-- Postcomposition by the vertical arrows of a commutative square commutes with
successive changes of the endpoints of an extension. -/
theorem extAddEquivOfIso_comp_mk₀_of_comm {X'' Y'' : C}
    (a : X ≅ X') (b : Y ≅ Y') (s : X' ≅ X'') (t : Y' ≅ Y'')
    (v : Z ≅ Z') {n : ℕ} (x : Ext.{w} X Y n) (c : Y ⟶ Z) (d : Y'' ⟶ Z')
    (hc : c ≫ v.hom = b.hom ≫ t.hom ≫ d) :
    extAddEquivOfIso (a ≪≫ s) v n (x.comp (Ext.mk₀ c) (add_zero n)) =
      (extAddEquivOfIso s t n (extAddEquivOfIso a b n x)).comp (Ext.mk₀ d) (add_zero n) := by
  simp only [extAddEquivOfIso_apply, Iso.trans_inv, Ext.comp_assoc_of_first_deg_zero,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc,
    Ext.mk₀_comp_mk₀, Category.assoc, hc]

/-- An exact functor commutes with changing the endpoints of an extension. -/
theorem _root_.CategoryTheory.Functor.mapExactFunctor_extAddEquivOfIso
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (a : X ≅ X') (b : Y ≅ Y') {n : ℕ} (x : Ext.{w} X Y n) :
    (extAddEquivOfIso a b n x).mapExactFunctor F =
      extAddEquivOfIso (F.mapIso a) (F.mapIso b) n (x.mapExactFunctor F : Ext.{w'} _ _ n) := by
  simp only [extAddEquivOfIso_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Functor.mapIso_inv, Functor.mapIso_hom]

/-- Isomorphic exact functors carry an extension to classes related by the corresponding
isomorphisms of its endpoints. -/
theorem extAddEquivOfIso_mapExactFunctor {F G : C ⥤ D}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ≅ G) {n : ℕ} (x : Ext.{w} X Y n) :
    extAddEquivOfIso (e.app X) (e.app Y) n (x.mapExactFunctor F : Ext.{w'} _ _ n) =
      (x.mapExactFunctor G : Ext.{w'} _ _ n) := by
  rw [extAddEquivOfIso_apply, Iso.app_inv, Iso.app_hom,
    Ext.mapExactFunctor_comp_mk₀_natTransApp, Ext.mk₀_comp_mk₀_assoc,
    Iso.inv_hom_id_app, Ext.mk₀_id_comp]

end TauCeti
