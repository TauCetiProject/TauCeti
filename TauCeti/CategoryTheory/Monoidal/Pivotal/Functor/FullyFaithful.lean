/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Monoidal

/-!
# Pivotal structures along fully faithful functors

Let `F : C ⥤ D` be a fully faithful strong monoidal functor between rigid categories. A pivotal
structure on `D` restricts to a pivotal structure on `C` for which `F` is pivotal. Its
component at `X` is the preimage of the component at `F X`, followed by the inverse of the
comparison `F Xᘁᘁ ≅ (F X)ᘁᘁ`. In particular, a pivotal structure restricts to every full monoidal
subcategory closed under duals.

## Main definitions

* `TauCeti.PivotalCategory.ofFullyFaithful`: the restricted pivotal structure.

## Main results

* `TauCeti.PivotalCategory.isPivotal_ofFullyFaithful`: the functor `F` is pivotal for it.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.PivotalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D] [RigidCategory D] [PivotalCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.Full] [F.Faithful]

/-- The component of the restricted pivotal structure. -/
private noncomputable def restrictIso (X : C) : X ≅ (doubleRightDualFunctor C).obj X :=
  F.preimageIso (pivotalIso.app (F.obj X) ≪≫ (F.mapDoubleRightDualNatIso.app X).symm)

private theorem map_restrictIso_hom (X : C) :
    F.map (restrictIso F X).hom ≫ F.mapDoubleRightDualNatIso.hom.app X =
      pivotalIso.hom.app (F.obj X) := by
  simp only [restrictIso, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
    Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

private theorem restrictIso_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (restrictIso F Y).hom = (restrictIso F X).hom ≫ (doubleRightDualFunctor C).map f := by
  refine F.map_injective ((cancel_mono (F.mapDoubleRightDualNatIso.hom.app Y)).mp ?_)
  have h := F.mapDoubleRightDualNatIso.hom.naturality f
  rw [Functor.comp_map, Functor.comp_map] at h
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, map_restrictIso_hom]
  refine Eq.trans ?_ (congrArg (F.map (restrictIso F X).hom ≫ ·) h).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  rw [map_restrictIso_hom]
  exact pivotalIso.hom.naturality (F.map f)

private theorem restrictIso_unit :
    (restrictIso F (𝟙_ C)).hom = ε (doubleRightDualFunctor C) := by
  refine F.map_injective ((cancel_epi (ε F)).mp
    ((cancel_mono (F.mapDoubleRightDualNatIso.hom.app (𝟙_ C))).mp ?_))
  have hκ := NatTrans.IsMonoidal.unit (τ := F.mapDoubleRightDualNatIso.hom)
  rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε] at hκ
  have hφ := NatTrans.IsMonoidal.unit (τ := (pivotalIso (C := D)).hom)
  rw [Functor.LaxMonoidal.id_ε] at hφ
  rw [Category.assoc, map_restrictIso_hom]
  refine ((pivotalIso (C := D)).hom.naturality (ε F)).trans (Eq.trans ?_ hκ.symm)
  exact congrArg (· ≫ (doubleRightDualFunctor D).map (ε F)) ((Category.id_comp _).symm.trans hφ)

private theorem restrictIso_tensor (X Y : C) :
    (restrictIso F (X ⊗ Y)).hom =
      ((restrictIso F X).hom ⊗ₘ (restrictIso F Y).hom) ≫ μ (doubleRightDualFunctor C) X Y := by
  refine F.map_injective ((cancel_epi (μ F X Y)).mp
    ((cancel_mono (F.mapDoubleRightDualNatIso.hom.app (X ⊗ Y))).mp ?_))
  have hκ := NatTrans.IsMonoidal.tensor (τ := F.mapDoubleRightDualNatIso.hom) X Y
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ] at hκ
  have hφ := NatTrans.IsMonoidal.tensor (τ := (pivotalIso (C := D)).hom) (F.obj X) (F.obj Y)
  rw [Functor.LaxMonoidal.id_μ] at hφ
  have hμ := Functor.LaxMonoidal.μ_natural F (restrictIso F X).hom (restrictIso F Y).hom
  have hXY := congrArg₂ (· ⊗ₘ ·) (map_restrictIso_hom F X) (map_restrictIso_hom F Y)
  rw [← tensorHom_comp_tensorHom] at hXY
  rw [Category.assoc, map_restrictIso_hom, F.map_comp, ← Category.assoc, ← hμ, Category.assoc,
    Category.assoc]
  refine ((pivotalIso (C := D)).hom.naturality (μ F X Y)).trans ?_
  refine (congrArg (· ≫ (doubleRightDualFunctor D).map (μ F X Y))
    ((Category.id_comp _).symm.trans hφ)).trans ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans hκ)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) hXY).symm
  exact Category.assoc _ _ _

/-- A pivotal structure restricts along a fully faithful strong monoidal functor. This is not an
instance, because it depends on the functor. -/
@[instance_reducible]
noncomputable def ofFullyFaithful : PivotalCategory C where
  pivotalIso := NatIso.ofComponents (restrictIso F) (restrictIso_naturality F)
  pivotalIso_isMonoidal :=
    { unit := (Category.id_comp _).trans (restrictIso_unit F)
      tensor := fun X Y => (Category.id_comp _).trans (restrictIso_tensor F X Y) }

/-- A fully faithful functor is pivotal for the restricted pivotal structure. -/
theorem isPivotal_ofFullyFaithful :
    letI := ofFullyFaithful F
    F.IsPivotal :=
  letI := ofFullyFaithful F
  F.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom.mpr fun X => by
    rw [← pivotalIso_hom_app, ← pivotalIso_hom_app, ← F.mapDoubleRightDualNatIso_hom_app]
    exact map_restrictIso_hom F X

end TauCeti.PivotalCategory
