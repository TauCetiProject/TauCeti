/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic

/-!
# Local coordinates of pulled-back free modules

Mathlib's `SheafOfModules.pullbackObjFreeIso` identifies the pullback of a free sheaf with
the free sheaf on the same generators. In the finite case the coordinates of a local section
in `TauCeti.SheafOfModules.freeBasis` transform entrywise by the map of coefficient rings.
For one generator this coordinate also computes the identification with the unit sheaf.
-/

public section

open CategoryTheory SheafOfModules

universe u v₁ v₂ u₁ u₂

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}} [Functor.IsContinuous F J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  [(pushforward.{u} φ).IsRightAdjoint]

-- These formulas are explicit rewrite rules. Simplification unfolds the functor and
-- coefficient projections in the types of the section maps before the rules can match them.

/-- On sections coming from the adjunction unit, the unit comparison acts by the ring map. -/
lemma pullbackObjUnitToUnit_app_unit (U : Cᵒᵖ) (r : S.obj.obj U) :
    (pullbackObjUnitToUnit φ).val.app (F.op.obj U)
      (((pullbackPushforwardAdjunction φ).unit.app (unit S)).val.app U r) =
        φ.hom.app U r := by
  have h := pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit φ
  rw [Adjunction.homEquiv_unit] at h
  exact (congrArg (fun g ↦ g.val.app U r) h).trans
    (unitToPushforwardObjUnit_val_app_apply φ r)

variable [HasWeakSheafify J AddCommGrpCat.{u}] [HasWeakSheafify K AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{u}] [F.Final]

/-- Pulling back a section in one summand keeps its index and maps its coefficient. -/
lemma pullbackObjFreeIso_hom_app_unit_ιFree {I : Type u} (i : I) (U : Cᵒᵖ) (r : S.obj.obj U) :
    (pullbackObjFreeIso φ I).hom.val.app (F.op.obj U)
      (((pullbackPushforwardAdjunction φ).unit.app (free I)).val.app U
        ((ιFree i).val.app U r)) =
      (ιFree (R := R) i).val.app (F.op.obj U) (φ.hom.app U r) := by
  have h := (pullbackPushforwardAdjunction φ).homEquiv_naturality_left
    (ιFree i) (pullbackObjFreeIso φ I).hom
  rw [pullback_map_ιFree_comp_pullbackObjFreeIso_hom, Adjunction.homEquiv_naturality_right,
    pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit,
    Adjunction.homEquiv_unit] at h
  exact congrArg (fun g ↦ g.val.app U r) h.symm

/-- The free-sheaf comparison sends each pulled-back basis section to its namesake. -/
lemma pullbackObjFreeIso_hom_app_unit_freeSection {I : Type u} (i : I) (U : Cᵒᵖ) :
    (pullbackObjFreeIso φ I).hom.val.app (F.op.obj U)
      (((pullbackPushforwardAdjunction φ).unit.app (free I)).val.app U
        ((freeSection (R := S) i).eval U)) =
      (freeSection (R := R) i).eval (F.op.obj U) := by
  have h := pullbackObjFreeIso_hom_app_unit_ιFree φ i U 1
  rw [map_one] at h
  exact h

end SheafOfModules

namespace TauCeti.SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {S : Sheaf J CommRingCat.{u}}

/-- The basis inclusion sends a coefficient to the corresponding multiple of the basis vector. -/
lemma ιFree_app_eq_smul_freeBasis {I : Type u} [Finite I] (i : I) (U : Cᵒᵖ) (r : S.obj.obj U) :
    (ιFree (R := ringCatSheaf S) i).val.app U r = r • freeBasis (R := S) I U i := by
  rw [freeBasis_apply]
  have h := ((ιFree (R := ringCatSheaf S) i).val.app U).hom.map_smul r (1 : S.obj.obj U)
  exact (congrArg ((ιFree (R := ringCatSheaf S) i).val.app U) (mul_one r).symm).trans h

/-- The canonical identification with the unit sheaf extracts the unique coordinate. -/
lemma freePUnitIsoUnit_hom_app (U : Cᵒᵖ)
    (t : (free (R := ringCatSheaf S) PUnit.{u + 1}).val.obj U) :
    (freePUnitIsoUnit (ringCatSheaf S)).hom.val.app U t =
      (freeBasis (R := S) PUnit U).repr t PUnit.unit := by
  have h := (freeBasis (R := S) PUnit U).sum_repr t
  rw [Fintype.sum_unique, ← ιFree_app_eq_smul_freeBasis, ← freePUnitIsoUnit_inv] at h
  conv_lhs => rw [← h]
  exact congrArg (fun g ↦ g.val.app U ((freeBasis (R := S) PUnit U).repr t PUnit.unit))
    (freePUnitIsoUnit (ringCatSheaf S)).inv_hom_id

variable {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf K CommRingCat.{u}} {F : C ⥤ D} [Functor.IsContinuous F J K] [F.Final]
  (φ : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj (ringCatSheaf R))
  [(pushforward.{u} φ).IsRightAdjoint]

/-- Pullback of a local section of a finite free sheaf maps each coordinate by the ring map. -/
lemma freeBasis_repr_pullbackObjFreeIso_hom_app_unit {I : Type u} [Finite I] (U : Cᵒᵖ)
    (t : (free (R := ringCatSheaf S) I).val.obj U) (i : I) :
    (freeBasis (R := R) I (F.op.obj U)).repr
      ((pullbackObjFreeIso φ I).hom.val.app (F.op.obj U)
        (((pullbackPushforwardAdjunction φ).unit.app (free I)).val.app U t)) i =
      φ.hom.app U ((freeBasis (R := S) I U).repr t i) := by
  let := Fintype.ofFinite I
  let c := fun j ↦ (freeBasis (R := S) I U).repr t j
  have h : ∑ j, (ιFree (R := ringCatSheaf S) j).val.app U (c j) = t := by
    simp_rw [ιFree_app_eq_smul_freeBasis]
    exact (freeBasis (R := S) I U).sum_repr t
  conv_lhs => rw [← h]
  -- The intermediate sum lives in the restriction of scalars along φ.
  erw [map_sum, map_sum]
  have hι (j : I) := (pullbackObjFreeIso_hom_app_unit_ιFree φ j U (c j)).trans
    (ιFree_app_eq_smul_freeBasis (S := R) j (F.op.obj U) (φ.hom.app U (c j)))
  simp_rw [hι]
  exact congrFun ((freeBasis (R := R) I (F.op.obj U)).repr_sum_self
    (fun j ↦ φ.hom.app U (c j))) i

end TauCeti.SheafOfModules
