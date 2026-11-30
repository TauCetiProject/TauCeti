/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Adjunctions across equivalent categories

The comparison of left adjoints obtained by restricting along equivalences
commutes with the unit after applying the comparison of right adjoints.
-/

public section

open CategoryTheory Functor

namespace CategoryTheory.Adjunction

section
variable {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']
variable {L : C ⥤ D} {R : D ⥤ C} {L' : C' ⥤ D'} {R' : D' ⥤ C'}
variable (a : L ⊣ R) (a' : L' ⊣ R') (e : C' ≌ C) (d : D' ≌ D)
variable (h : R ⋙ e.inverse ≅ d.inverse ⋙ R')

/-- Transfer a comparison of right adjoints along the two equivalences. -/
private def restrictionRightIso : R' ⋙ e.functor ≅ d.functor ⋙ R :=
    (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight d.unitIso _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft d.functor ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight h.symm _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft R e.counitIso ≪≫ Functor.rightUnitor _)

/-- The transferred comparison at a restricted object cancels the target counit. -/
private theorem restrictionRightIso_hom_app_comp_counit (Y : D) :
    (restrictionRightIso e d h).hom.app (d.inverse.obj Y) ≫ R.map (d.counitIso.hom.app Y) =
      e.functor.map (h.inv.app Y) ≫ e.counitIso.hom.app (R.obj Y) := by
  let T := d.inverse.obj Y
  let r := restrictionRightIso e d h
  let k : R.obj (d.functor.obj T) ⟶ R.obj Y := R.map (d.counitIso.hom.app Y)
  have hr (Z : D') : r.hom.app Z =
      e.functor.map (R'.map (d.unitIso.hom.app Z)) ≫
        e.functor.map (h.inv.app (d.functor.obj Z)) ≫
          e.counitIso.hom.app (R.obj (d.functor.obj Z)) := by
    simp [r, restrictionRightIso]
  have hk : e.functor.map (e.inverse.map k) ≫ e.counitIso.hom.app (R.obj Y) =
      e.counitIso.hom.app (R.obj (d.functor.obj T)) ≫ k :=
    e.counitIso.hom.naturality k
  rw [hr, Category.assoc, Category.assoc, ← hk,
    ← e.functor.map_comp_assoc, ← e.functor.map_comp_assoc]
  have hn := h.inv.naturality (d.counitIso.hom.app Y)
  -- The composite functors in the naturality equation act by successive maps.
  change R'.map (d.inverse.map (d.counitIso.hom.app Y)) ≫ h.inv.app Y =
    h.inv.app (d.functor.obj T) ≫ e.inverse.map k at hn
  rw [Category.assoc, ← hn, ← Category.assoc, ← R'.map_comp,
    d.unit_inverse_comp Y]
  exact congrArg (fun h ↦ e.functor.map h ≫ e.counitIso.hom.app (R.obj Y))
    ((congrArg (· ≫ h.inv.app Y) (R'.map_id T)).trans (Category.id_comp _))

/-- The transported right comparison cancels the two counits on a map from the original source. -/
private theorem restrictionRightIso_cancel_counits {X : C} (Y : D) (u : X ⟶ R.obj Y) :
    e.counitIso.inv.app X ≫ e.functor.map (e.inverse.map u ≫ h.hom.app Y) ≫
        ((restrictionRightIso e d h).hom.app (d.inverse.obj Y) ≫
          R.map (d.counitIso.hom.app Y)) = u := by
  have hcompat := restrictionRightIso_hom_app_comp_counit e d h Y
  rw [hcompat]
  have hn₀ : e.functor.map (h.hom.app Y) ≫ e.functor.map (h.inv.app Y) = 𝟙 _ := by
    rw [← e.functor.map_comp, h.hom_inv_id_app, e.functor.map_id]
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hn₀]
  have hn : e.functor.map (e.inverse.map u) ≫ e.counitIso.hom.app (R.obj Y) =
      e.counitIso.hom.app X ≫ u := e.counitIso.hom.naturality u
  rw [hn, e.counitIso.inv_hom_id_app_assoc]

/-- A comparison of right adjoints across equivalent categories gives the
corresponding comparison of their left adjoints. -/
def restrictionLeftIso : e.inverse ⋙ L' ≅ L ⋙ d.inverse :=
  ((e.symm.toAdjunction.comp a').ofNatIsoRight (restrictionRightIso e d h)).leftAdjointUniq
    (a.comp d.symm.toAdjunction)

/-- The restriction comparison of left adjoints intertwines the two units. -/
private theorem restrictionLeftIso_unit_app (X : C) :
    (a'.unit.app (e.inverse.obj X)) ≫ R'.map ((restrictionLeftIso a a' e d h).hom.app X) =
      e.inverse.map (a.unit.app X) ≫ h.hom.app (L.obj X) := by
  let a₁ := (e.symm.toAdjunction.comp a').ofNatIsoRight (restrictionRightIso e d h)
  let a₂ := a.comp d.symm.toAdjunction
  let α := restrictionLeftIso a a' e d h
  have hh := a₁.unit_leftAdjointUniq_hom_app a₂ X
  -- Both adjunctions have the same composite right adjoint.
  change a₁.unit.app X ≫ (d.functor ⋙ R).map (α.hom.app X) = a₂.unit.app X at hh
  simp only [a₁, a₂, Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Adjunction.comp_unit_app,
    Equivalence.toAdjunction_unit] at hh
  let Y := L.obj X
  let T := d.inverse.obj Y
  let r := restrictionRightIso e d h
  let k : R.obj (d.functor.obj T) ⟶ R.obj Y := R.map (d.counitIso.hom.app Y)
  let η := a'.unit.app (e.inverse.obj X)
  let t := α.hom.app X
  let b := r.hom.app T ≫ k
  have hnat : e.functor.map (R'.map t) ≫ r.hom.app T =
      r.hom.app (L'.obj (e.inverse.obj X)) ≫ R.map (d.functor.map t) :=
    r.hom.naturality t
  have hh' : (e.counitIso.inv.app X ≫ e.functor.map η ≫
        r.hom.app (L'.obj (e.inverse.obj X))) ≫ R.map (d.functor.map t) =
      a.unit.app X ≫ R.map (d.counitIso.inv.app Y) := by
    have h₀ : ((e.counitIso.inv.app X ≫ e.functor.map η) ≫
        r.hom.app (L'.obj (e.inverse.obj X))) ≫ R.map (d.functor.map t) =
      a.unit.app X ≫ R.map (d.counitIso.inv.app Y) := hh
    exact (congrArg (· ≫ R.map (d.functor.map t))
      (Category.assoc (e.counitIso.inv.app X) (e.functor.map η) _).symm).trans h₀
  have hCancel : R.map (d.counitIso.inv.app Y) ≫ k = 𝟙 _ := by
    rw [← R.map_comp, d.counitIso.inv_hom_id_app, R.map_id]
  have hLeft : e.counitIso.inv.app X ≫ e.functor.map (η ≫ R'.map t) ≫ b =
      a.unit.app X := by
    dsimp only [b]
    have hh'' := congrArg (· ≫ k) hh'
    simp only [Category.assoc, hCancel] at hh''
    simpa only [Functor.map_comp, Category.assoc, reassoc_of% hnat] using
      hh''.trans (Category.comp_id (a.unit.app X))
  have hRight : e.counitIso.inv.app X ≫
      e.functor.map (e.inverse.map (a.unit.app X) ≫ h.hom.app Y) ≫ b = a.unit.app X :=
    restrictionRightIso_cancel_counits e d h Y (a.unit.app X)
  apply e.functor.map_injective
  have _ : IsIso b := by dsimp only [b, k]; infer_instance
  exact (cancel_epi (e.counitIso.inv.app X)).1 ((cancel_mono b).1 (by
    simpa only [Category.assoc] using hLeft.trans hRight.symm))

/-- The restriction isomorphism is the canonical inverse mate of the right-adjoint comparison. -/
theorem restrictionLeftIso_hom :
    (restrictionLeftIso a a' e d h).hom = (mateEquiv a a').symm h.hom := by
  ext X
  apply (a'.homEquiv _ _).injective
  rw [a'.homEquiv_apply, a'.homEquiv_apply, restrictionLeftIso_unit_app,
    unit_mateEquiv_symm a a' h.hom X]
  rfl

/-- An invertible right-adjoint comparison has an invertible inverse mate
when both horizontal functors are equivalences. -/
theorem isIso_mateEquiv_symm_of_equivalences :
    IsIso ((mateEquiv a a').symm h.hom) :=
  restrictionLeftIso_hom a a' e d h ▸ (restrictionLeftIso a a' e d h).isIso_hom

end

end CategoryTheory.Adjunction
