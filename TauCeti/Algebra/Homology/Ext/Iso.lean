/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Changing endpoints of Yoneda products

Transport along isomorphisms respects composition of extensions. At a shared
endpoint, the two changes cancel. At an outer endpoint, a commutative square
controls how transport interacts with postcomposition by a morphism.

Adapted from the unpublished `KoszulLeftProduct.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public section

namespace CategoryTheory.Iso

open Abelian TauCeti

universe w
variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {X X' Y Y' Z Z' : C}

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

end CategoryTheory.Iso
