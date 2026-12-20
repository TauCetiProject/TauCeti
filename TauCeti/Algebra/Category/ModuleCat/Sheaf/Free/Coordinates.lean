/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic

/-!
# Local coordinates of pulled-back free modules

Mathlib's `SheafOfModules.pullbackObjFreeIso` identifies the pullback of a free sheaf with
the free sheaf on the same generators. In the finite case the coordinates of a local section
in `TauCeti.SheafOfModules.freeBasis` transform entrywise by the map of coefficient rings.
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

variable [HasWeakSheafify J AddCommGrpCat.{u}] [HasWeakSheafify K AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{u}] [F.Final]

/-- Pulling back a section in one summand keeps its index and maps its coefficient. -/
lemma pullbackObjFreeIso_hom_val_app_unit_ιFree {I : Type u} (i : I) (U : Cᵒᵖ) (r : S.obj.obj U) :
    (pullbackObjFreeIso φ I).hom.val.app (F.op.obj U)
      (((pullbackPushforwardAdjunction φ).unit.app (free I)).val.app U
        ((ιFree i).val.app U r)) =
      (ιFree (R := R) i).val.app (F.op.obj U) (φ.hom.app U r) := by
  have h := (pullbackPushforwardAdjunction φ).unit.naturality (ιFree (R := S) i)
  rw [Functor.id_map, Functor.comp_map] at h
  -- For ModuleCat.comp_apply to match, view the coefficient as a section of the unit module.
  let a : (unit S).val.obj U := r
  have e := congrArg (fun g ↦ g.val.app U a) h
  let x : ((pullback φ).obj (unit S)).val.obj (F.op.obj U) :=
    ((pullbackPushforwardAdjunction φ).unit.app (unit S)).val.app U r
  have f := congrArg (fun g ↦ g.val.app (F.op.obj U) x)
    (pullback_map_ιFree_comp_pullbackObjFreeIso_hom φ i)
  simp only [comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply] at e f
  rw [pushforward_map_val] at e
  have en := e.trans (PresheafOfModules.pushforward_map_app_apply φ.hom
    ((pullback φ).map (ιFree i)).val U _)
  refine (congrArg ((pullbackObjFreeIso φ I).hom.val.app (F.op.obj U)) en).trans (f.trans ?_)
  exact congrArg ((ιFree (R := R) i).val.app (F.op.obj U))
    (pullbackObjUnitToUnit_val_app_unit_val_app φ U r)

/-- The free-sheaf comparison sends each pulled-back basis section to its namesake. -/
lemma pullbackObjFreeIso_hom_val_app_unit_freeSection {I : Type u} (i : I) (U : Cᵒᵖ) :
    (pullbackObjFreeIso φ I).hom.val.app (F.op.obj U)
      (((pullbackPushforwardAdjunction φ).unit.app (free I)).val.app U
        ((freeSection (R := S) i).eval U)) =
      (freeSection (R := R) i).eval (F.op.obj U) := by
  have h := pullbackObjFreeIso_hom_val_app_unit_ιFree φ i U 1
  rw [ιFree_val_app_eq_smul_freeSection, one_smul, map_one] at h
  -- The pushforward ring at U is R at F.op.obj U, so specify the target ring explicitly.
  exact h.trans ((ιFree_val_app_eq_smul_freeSection (R := R) i (F.op.obj U) 1).trans
    (one_smul _ _))

end SheafOfModules

namespace TauCeti.SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {S : Sheaf J CommRingCat.{u}}

variable {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf K CommRingCat.{u}} {F : C ⥤ D} [Functor.IsContinuous F J K] [F.Final]
  (φ : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj (ringCatSheaf R))
  [(pushforward.{u} φ).IsRightAdjoint]

/-- Pullback of a local section of a finite free sheaf maps each coordinate by the ring map. -/
lemma freeBasis_repr_pullbackObjFreeIso_hom_val_app_unit {I : Type u} [Finite I] (U : Cᵒᵖ)
    (t : (free (R := ringCatSheaf S) I).val.obj U) (i : I) :
    (freeBasis (R := R) I (F.op.obj U)).repr
      ((pullbackObjFreeIso φ I).hom.val.app (F.op.obj U)
        (((pullbackPushforwardAdjunction φ).unit.app (free I)).val.app U t)) i =
      φ.hom.app U ((freeBasis (R := S) I U).repr t i) := by
  let := Fintype.ofFinite I
  let c := fun j ↦ (freeBasis (R := S) I U).repr t j
  have h : ∑ j, (ιFree (R := ringCatSheaf S) j).val.app U (c j) = t := by
    simp_rw [ιFree_val_app_eq_smul_freeBasis]
    exact (freeBasis (R := S) I U).sum_repr t
  -- The intermediate sum lives in the restriction of scalars along φ.
  let f := (((pullbackPushforwardAdjunction φ).unit.app (free I)).val.app U).hom
  let g := ((pullbackObjFreeIso φ I).hom.val.app (F.op.obj U)).hom
  let d : I → R.obj.obj (F.op.obj U) := fun j ↦ φ.hom.app U (c j)
  have he : g (f t) = ∑ j, d j • freeBasis (R := R) I (F.op.obj U) j := by
    rw [← h, map_sum f]
    refine (map_sum g _ _).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    exact (pullbackObjFreeIso_hom_val_app_unit_ιFree φ j U (c j)).trans
      (ιFree_val_app_eq_smul_freeBasis (R := R) j (F.op.obj U) (φ.hom.app U (c j)))
  refine (congrArg (fun x ↦ (freeBasis (R := R) I (F.op.obj U)).repr x i) he).trans ?_
  exact congrFun ((freeBasis (R := R) I (F.op.obj U)).repr_sum_self d) i

end TauCeti.SheafOfModules
