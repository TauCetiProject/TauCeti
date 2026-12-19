/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor

/-!
# Natural comparisons with the fourth right dual

A natural double-dual comparison gives a natural fourth-dual comparison by composing with
inverse right-adjoint mates at right duals. Only right rigidity is required; monoidality is
not asserted.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u

/-- A natural double-dual comparison induces a natural fourth-dual comparison by taking
inverse right-adjoint mates at right duals. No monoidality hypothesis is used. -/
noncomputable def fourthDualNatIsoOfDoubleDual
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) :
    𝟭 C ≅ doubleRightDualFunctor C ⋙ doubleRightDualFunctor C :=
  NatIso.ofComponents
    (fun X ↦ (a.app X : X ≅ (Xᘁ : C)ᘁ) ≪≫
      Iso.rightAdjointMate (X := (((Xᘁ : C)ᘁ : C)ᘁ)) (Y := (Xᘁ : C))
        (a.app (Xᘁ : C)).symm)
    (fun {X Y} (f : X ⟶ Y) ↦ by
      -- `rw` and `simp` cannot identify the opaque dual-functor objects with iterated
      -- right duals at implicit transparency; `erw` unfolds these object aliases.
      erw [Iso.trans_hom, Iso.trans_hom, Iso.rightAdjointMate_hom,
        Iso.rightAdjointMate_hom, Iso.symm_hom, Iso.symm_hom]
      let ax : X ⟶ (Xᘁ : C)ᘁ := a.hom.app X
      let ay : Y ⟶ (Yᘁ : C)ᘁ := a.hom.app Y
      let ux : (((Xᘁ : C)ᘁ : C)ᘁ) ⟶ (Xᘁ : C) := a.inv.app (Xᘁ : C)
      let uy : (((Yᘁ : C)ᘁ : C)ᘁ) ⟶ (Yᘁ : C) := a.inv.app (Yᘁ : C)
      have h0 : fᘁᘁᘁ ≫ ux = uy ≫ fᘁ := a.inv.naturality (rightAdjointMate f)
      have h := congrArg
        (fun g : (((Yᘁ : C)ᘁ : C)ᘁ) ⟶ (Xᘁ : C) ↦ rightAdjointMate g) h0
      simp only [comp_rightAdjointMate] at h
      have ha : f ≫ ay = ax ≫ fᘁᘁ := a.hom.naturality f
      -- The dual functor objects and iterated right duals agree by unfolding; the typed
      -- local components make that identification explicit before using naturality.
      change f ≫ ay ≫ uyᘁ = (ax ≫ uxᘁ) ≫ fᘁᘁᘁᘁ
      rw [← Category.assoc, ha, Category.assoc, ← h, ← Category.assoc])

/-- The fourth-dual construction has the prescribed component isomorphisms. -/
theorem fourthDualNatIsoOfDoubleDual_app
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) :
    (fourthDualNatIsoOfDoubleDual a).app X =
      (a.app X : X ≅ (Xᘁ : C)ᘁ) ≪≫
        Iso.rightAdjointMate (X := (((Xᘁ : C)ᘁ : C)ᘁ)) (Y := (Xᘁ : C))
        (a.app (Xᘁ : C)).symm := by
  rfl

/-- The forward component is the double-dual component followed by the inverse dual mate. -/
@[simp] theorem fourthDualNatIsoOfDoubleDual_hom_app
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) :
    (fourthDualNatIsoOfDoubleDual a).hom.app X =
      a.hom.app X ≫ (a.inv.app (Xᘁ : C))ᘁ := by
  rw [← Iso.app_hom, fourthDualNatIsoOfDoubleDual_app]
  -- The mate's object arguments use dual-functor aliases, so implicit rewriting fails.
  erw [Iso.trans_hom, Iso.rightAdjointMate_hom, Iso.symm_hom]
  rfl

/-- The inverse component reverses the two comparisons. -/
@[simp] theorem fourthDualNatIsoOfDoubleDual_inv_app
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (a : 𝟭 C ≅ doubleRightDualFunctor C) (X : C) :
    (fourthDualNatIsoOfDoubleDual a).inv.app X =
      (a.hom.app (Xᘁ : C))ᘁ ≫ a.inv.app X := by
  rw [← Iso.app_inv, fourthDualNatIsoOfDoubleDual_app]
  -- As in the forward component, explicitly unfold the dual-functor object aliases.
  erw [Iso.trans_inv, Iso.rightAdjointMate_inv, Iso.symm_inv]
  rfl

end TauCeti
