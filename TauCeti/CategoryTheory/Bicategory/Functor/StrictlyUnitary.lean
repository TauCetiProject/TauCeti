/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
public import TauCeti.CategoryTheory.Bicategory.Basic
import TauCeti.CategoryTheory.Iso.HEq

/-!
# Unitor comparisons for strictly unitary pseudofunctors

The comparison formulas used by represented path naturality need strict preservation of
identities, while composition comparisons may remain nontrivial. They follow from Mathlib's
`Pseudofunctor.mapComp_id_left` and `Pseudofunctor.mapComp_id_right`.
-/

public section

namespace CategoryTheory.StrictlyUnitaryPseudofunctor

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

variable (H : StrictlyUnitaryPseudofunctor B C)

/-- Postcomposing a unitor-flanked `2`-isomorphism by a strictly unitary pseudofunctor produces
the mapped
`2`-isomorphism flanked by unitors after inserting the two `mapComp` comparisons. -/
theorem mapComp_symm_trans_map₂Iso_trans_mapComp_heq
    {a b : B} {S T : a ⟶ b} (σ : S ≅ T) :
    HEq ((H.toPseudofunctor.mapComp S (𝟙 b)).symm ≪≫
          H.toPseudofunctor.map₂Iso (ρ_ S ≪≫ σ ≪≫ (λ_ T).symm) ≪≫
          H.toPseudofunctor.mapComp (𝟙 a) T)
      (ρ_ (H.map S) ≪≫ H.toPseudofunctor.map₂Iso σ ≪≫ (λ_ (H.map T)).symm) := by
  refine Iso.hext _ _ (congrArg (H.map S ≫ ·) (H.map_id b))
    (congrArg (· ≫ H.map T) (H.map_id a)) ?_
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp]
  rw [H.toPseudofunctor.mapComp_id_right_inv, H.toPseudofunctor.mapComp_id_left_hom]
  simp only [Category.assoc, PrelaxFunctor.map₂_inv_hom_assoc]
  rw [H.mapId_eq_eqToIso, H.mapId_eq_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight]
  exact (eqToHom_comp_heq _ _).trans
    (by simpa only [Category.assoc] using
      comp_eqToHom_heq ((ρ_ (H.map S)).hom ≫ H.map₂ σ.hom ≫ (λ_ (H.map T)).inv) _)

/-- The mapped identity equivalence unit, including `mapId` and `mapComp`, gives `(ρ_ (𝟙 (H.obj
a))).inv`
heterogeneously. -/
theorem mapId_inv_comp_map₂_rightUnitor_inv_comp_mapComp_hom_heq (a : B) :
    HEq ((H.toPseudofunctor.mapId a).inv ≫ H.map₂ (ρ_ (𝟙 a)).inv ≫
          (H.toPseudofunctor.mapComp (𝟙 a) (𝟙 a)).hom)
      (ρ_ (𝟙 (H.obj a))).inv := by
  rw [H.toPseudofunctor.mapComp_id_right_hom]
  simp only [PrelaxFunctor.map₂_inv_hom_assoc]
  rw [H.mapId_eq_eqToIso]
  simp only [eqToIso.inv, whiskerLeft_eqToHom]
  exact (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
    (congr_arg_heq (fun x : H.obj a ⟶ H.obj a ↦ (ρ_ x).inv) (H.map_id a)))

/-- The mapped identity equivalence counit, including `mapComp` and `mapId`, gives `(ρ_ (𝟙
(H.obj a))).hom`
heterogeneously. -/
theorem mapComp_inv_comp_map₂_rightUnitor_hom_comp_mapId_hom_heq (a : B) :
    HEq ((H.toPseudofunctor.mapComp (𝟙 a) (𝟙 a)).inv ≫ H.map₂ (ρ_ (𝟙 a)).hom ≫
          (H.toPseudofunctor.mapId a).hom)
      (ρ_ (𝟙 (H.obj a))).hom := by
  rw [H.toPseudofunctor.mapComp_id_right_inv]
  simp only [Category.assoc, PrelaxFunctor.map₂_inv_hom_assoc]
  rw [H.mapId_eq_eqToIso]
  simp only [eqToIso.hom, whiskerLeft_eqToHom]
  exact (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
    (congr_arg_heq (fun x : H.obj a ⟶ H.obj a ↦ (ρ_ x).hom) (H.map_id a)))

end CategoryTheory.StrictlyUnitaryPseudofunctor
