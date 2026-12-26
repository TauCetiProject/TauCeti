/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import TauCeti.Algebra.Homology.DerivedCategory.Heart

/-!
# Full faithfulness on shifted stalks

For an exact functor, bijectivity on Ext for a fixed pair of objects gives bijectivity
on morphisms between the corresponding stalks and their shifts. No assumptions on
projectives or injectives are needed.
-/

public section

namespace CategoryTheory.Functor

open Abelian Limits _root_.DerivedCategory

universe w w' t t' v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{t'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [HasExt.{w} C] [HasExt.{w'} D]

/-- If the Ext comparison is bijective for `X` and `Y` in every nonnegative degree, the
derived functor induces a bijection from the stalk of `X` to every shift of the stalk of `Y`. -/
theorem mapDerivedCategory_map_bijective_singleFunctor_shift (X Y : C)
    (h : ∀ k : ℕ, Function.Bijective (F.mapExtAddHom X Y k)) (n : ℤ) :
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
    rw [ιHeart_eq_singleFunctor] at hC hD
    exact ⟨fun {f g} _ ↦ (hC f hn).trans (hC g hn).symm,
      fun g ↦ ⟨0, (hD _ hn).trans (hD g hn).symm⟩⟩
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  apply (Equiv.bijective_comp (Ext.homEquiv (X := X) (Y := Y) (n := k)) _).mp
  -- Fix the codomain first: the composite functor and ShiftedHom give defeq presentations.
  refine (congrArg Function.Bijective ?_).mpr (Ext.homEquiv.bijective.comp (h k))
  funext α
  simp only [Function.comp_apply, Functor.mapExtAddHom_apply]
  change cmp (F.mapDerivedCategory.map α.hom) = (Ext.mapExactFunctor F α).hom
  rw [Ext.mapExactFunctor_hom]
  simp only [cmp, e, Iso.homCongr_apply, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.app_inv, ShiftedHom.map, Category.assoc]

end CategoryTheory.Functor
