/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import TauCeti.Algebra.Homology.DerivedCategory.Heart

/-!
# Full faithfulness on shifted stalks

An exact fully faithful functor preserving projectives induces bijections on morphisms
between stalks and their shifts when the source has enough projectives. This translates
the comparison of Ext groups into a statement about the derived functor itself.
-/

public section

namespace CategoryTheory.Functor

open Abelian Limits _root_.DerivedCategory

universe t t' v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{t'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- A fully faithful exact functor preserving projectives induces a bijection on morphisms
from a stalk to every shift of a stalk, provided the source has enough projectives. -/
theorem map_bijective_single_shift [F.Full] [F.Faithful] [EnoughProjectives C]
    [F.PreservesProjectiveObjects] (X Y : C) (n : ℤ) :
    Function.Bijective (F.mapDerivedCategory.map :
      ((singleFunctor C 0).obj X ⟶ ((singleFunctor C 0).obj Y)⟦n⟧) →
      (F.mapDerivedCategory.obj ((singleFunctor C 0).obj X) ⟶
        F.mapDerivedCategory.obj (((singleFunctor C 0).obj Y)⟦n⟧))) := by
  -- Identify the images of both stalks, including the comparison for the shift.
  let e := F.mapDerivedCategorySingleFunctor 0
  let cmp := (e.app X).homCongr
    ((F.mapDerivedCategory.commShiftIso n).app ((singleFunctor C 0).obj Y) ≪≫
      (shiftFunctor _ n).mapIso (e.app Y))
  apply (Equiv.comp_bijective _ cmp).mp
  obtain hn | hn := lt_or_ge n 0
  · have hC := (TStructure.t (C := C)).eq_zero_of_hom_ιHeart_obj_shift_neg (H := C)
      (X := X) (Y := Y) (n := n)
    have hD := (TStructure.t (C := D)).eq_zero_of_hom_ιHeart_obj_shift_neg (H := D) (X := F.obj X)
      (Y := F.obj Y) (n := n)
    exact ⟨fun {f g} _ ↦ (hC f hn).trans (hC g hn).symm,
      fun g ↦ ⟨0, (hD _ hn).trans (hD g hn).symm⟩⟩
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have := hasExt_of_hasDerivedCategory C
  have := hasExt_of_hasDerivedCategory D
  apply (Equiv.bijective_comp (Ext.homEquiv (X := X) (Y := Y) (n := k)) _).mp
  have h := F.mapExt_bijective_of_preservesProjectiveObjects X Y k
  -- Unfold Ext.homEquiv on both sides to expose the underlying shifted morphisms.
  convert! Ext.homEquiv.bijective.comp h using 1
  funext α
  change cmp (F.mapDerivedCategory.map α.hom) = (α.mapExactFunctor F).hom
  rw [Ext.mapExactFunctor_hom]
  simp only [cmp, e, Iso.homCongr_apply, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.app_inv, ShiftedHom.map, Category.assoc]

end CategoryTheory.Functor
