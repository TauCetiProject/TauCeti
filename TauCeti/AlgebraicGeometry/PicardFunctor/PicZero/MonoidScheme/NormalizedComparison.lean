/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Bidual.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Normalization

/-!
# Comparison of normalized Picard families

The universal families have chosen trivializations on their second unit axes. When all global
functions on the second axis come from the base, compatibility with the first rigidification
at the common unit determines the second trivialization and gives a comparison on both axes.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Opposite TauCeti.AlgebraicGeometry TauCeti.GroupScheme Over.Hom

namespace CategoryTheory.Functor.RepresentableBy

universe u

noncomputable section

open Scheme.Modules

local notation "s[" A "," T "]" =>
  baseChangeSection (Over.hom A) (Over.Hom.left η[A])
    (Eq.trans (Over.w η[A]) Over.tensorUnit_hom) T
local notation "k[" A "," P "]" => s[P,A] ≫ Iso.hom (pullbackSymmetry (Over.hom A) (Over.hom P))

variable {S : Scheme.{u}} {G H P R : Over S} [MonObj G] [MonObj H]
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  (hR : (rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy R)

private def unitAxisNormalization :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    RigidifiedIso (hP.rigidifiedPicardZeroUniversalBundle.pullback (unitAxes_comm G P))
      (.trivial η[G].left) := by
  letI := CommGrpObj.ofRepresentableBy P _ hP
  let L := hP.rigidifiedPicardZeroUniversalBundle
  let e := hP.universalRigidifiedLineBundleUnitIso (rigidifiedPicardZeroFunctorι G)
    L hP.mk_rigidifiedPicardZeroUniversalBundle
  let j := graphSection (show G ⟶ Over.mk G.hom from 𝟙 G)
  let a := baseChangeMap G.hom (1 : G ⟶ P)
  have w : η[G].left ≫ j = η[G].left ≫ s[G,G] := by
    apply Limits.pullback.hom_ext <;> simp [j, Over.w_assoc, Over.tensorUnit_hom]
  have h : η[G].left ≫ j ≫ a = η[P].left ≫ s[G,P] :=
    (congrArg (η[G].left ≫ ·)
      (baseChangeSection_comp_pullbackSymmetry_hom (A := G) η[P])).symm.trans (unitAxes_comm G P)
  have w' : η[G].left ≫ j ≫ a = (η[G].left ≫ (1 : G ⟶ P).left) ≫ s[G,P] := by
    simpa only [CategoryTheory.Hom.one_def, ← Over.comp_left, comp_toUnit_assoc, toUnit_unit,
      Category.id_comp] using h
  have hg : η[G].left ≫ (1 : G ⟶ P).left = η[P].left := by
    simp only [CategoryTheory.Hom.one_def, ← Over.comp_left, comp_toUnit_assoc, toUnit_unit,
      Category.id_comp]
  -- The square for the diagonal is the restriction of the two axes to their common unit.
  exact (RigidifiedIso.pullbackCongr (baseChangeSection_comp_pullbackSymmetry_hom
    (A := G) η[P]) (unitAxes_comm G P) h L).trans
      ((pullbackBaseCongr hg.symm h w' L).trans
        ((RigidifiedIso.pullbackComp
          (baseChangeSection_comp_baseChangeMap G.hom η[G].left _ (1 : G ⟶ P)) w w' L).symm.trans
            ((e.pullback w).trans (RigidifiedIso.pullbackTrivial w))))

/-- The chosen trivialization on the unit-parameter axis. Compatibility at the common unit
determines it when all global functions on `G` come from the base. -/
def rigidifiedPicardZeroUniversalBundleSecondAxisIso :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    (Scheme.Modules.pullback k[G,P]).obj hP.rigidifiedPicardZeroUniversalBundle.lineBundle.obj ≅
      𝟙_ G.left.Modules := (unitAxisNormalization hP).iso

/-- At the common unit, the second-axis trivialization agrees with the rigidification. -/
theorem rigidifiedPicardZeroUniversalBundleSecondAxisIso_at_unit :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    (Scheme.Modules.pullback η[G].left).map
        hP.rigidifiedPicardZeroUniversalBundleSecondAxisIso.hom ≫
      (pullbackObjUnitIso η[G].left).hom =
      (hP.rigidifiedPicardZeroUniversalBundle.pullback (unitAxes_comm G P)).rigidification.hom :=
  (unitAxisNormalization hP).comm

/-- If functions on `G` come from the base, compatibility at the common unit determines the
second-axis trivialization. -/
theorem rigidifiedPicardZeroUniversalBundleSecondAxisIso_unique
    (hG : Function.Surjective G.hom.appTop) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    ∀ i : RigidifiedIso (hP.rigidifiedPicardZeroUniversalBundle.pullback (unitAxes_comm G P))
        (.trivial η[G].left), i.iso = hP.rigidifiedPicardZeroUniversalBundleSecondAxisIso := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  intro i
  exact congrArg RigidifiedIso.iso
    (RigidifiedLineBundle.rigidifiedIso_eq_of_autSubgroup_eq_bot _
      (RigidifiedLineBundle.autSubgroup_eq_bot_of_comp_eq_id _
        (η[G].w.trans Over.tensorUnit_hom) hG) i (unitAxisNormalization hP))

private theorem compareSecondAxis {W A B Y : Scheme.{u}}
    {s : A ⟶ Y} {t : B ⟶ Y} {u : W ⟶ A} {v : W ⟶ B} {p : B ⟶ W}
    (w : v ≫ t = u ≫ s) (hp : v ≫ p = 𝟙 W) (hB : Function.Surjective p.appTop)
    {L M : RigidifiedLineBundle s} (e : RigidifiedIso L M)
    (iL : RigidifiedIso (L.pullback w) (.trivial v))
    (iM : RigidifiedIso (M.pullback w) (.trivial v)) :
    (Scheme.Modules.pullback t).map e.iso.hom ≫ iM.iso.hom = iL.iso.hom := by
  have h := RigidifiedLineBundle.rigidifiedIso_eq_of_autSubgroup_eq_bot _
    (RigidifiedLineBundle.autSubgroup_eq_bot_of_comp_eq_id _ hp hB) ((e.pullback w).trans iM) iL
  have he := congrArg RigidifiedIso.iso h
  rw [RigidifiedIso.trans_iso, RigidifiedIso.pullback_iso] at he
  exact congrArg Iso.hom he

/-- The rigidified comparison of the two universal families also respects their chosen
trivializations on the parameter-unit axis, as soon as global functions on the source scheme
come from the base. -/
theorem exists_iso_pullback_rigidifiedPicardZeroUniversalBundle_both_axes
    (f : G ⟶ H) [IsMonHom f] (hG : Function.Surjective G.hom.appTop) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    letI := CommGrpObj.ofRepresentableBy R _ hR
    let d := hP.rigidifiedPicardZeroPullbackMap hR f
    letI := hP.isMonHom_rigidifiedPicardZeroPullbackMap hR f
    let A := hR.rigidifiedPicardZeroUniversalBundle.pullback
      ((baseChangeSection_comp_whiskerLeft_left (η[G].w.trans Over.tensorUnit_hom)
        (η[H].w.trans Over.tensorUnit_hom) f (Over.one_hom_left f) R).trans
        (Category.id_comp _).symm)
    let B := hP.rigidifiedPicardZeroUniversalBundle.pullback
      (baseChangeSection_comp_baseChangeMap G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) d)
    ∃ e : RigidifiedIso A B,
      (Scheme.Modules.pullback k[G,R]).map e.iso.hom ≫
          (RigidifiedLineBundle.pullbackRigidification
            (baseChangeSection_comp_pullbackSymmetry_hom_comp_baseChangeMap d (IsMonHom.one_hom d))
            hP.rigidifiedPicardZeroUniversalBundle.lineBundle.obj
            hP.rigidifiedPicardZeroUniversalBundleSecondAxisIso).hom =
        (RigidifiedLineBundle.pullbackRigidification
          (baseChangeSection_comp_pullbackSymmetry_hom_comp_whiskerLeft_left f)
          hR.rigidifiedPicardZeroUniversalBundle.lineBundle.obj
          hR.rigidifiedPicardZeroUniversalBundleSecondAxisIso).hom := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let := CommGrpObj.ofRepresentableBy R _ hR
  let d := hP.rigidifiedPicardZeroPullbackMap hR f
  let := hP.isMonHom_rigidifiedPicardZeroPullbackMap hR f
  let wA := (baseChangeSection_comp_whiskerLeft_left (η[G].w.trans Over.tensorUnit_hom)
    (η[H].w.trans Over.tensorUnit_hom) f (Over.one_hom_left f) R).trans (Category.id_comp _).symm
  let wB := baseChangeSection_comp_baseChangeMap G.hom η[G].left
    (η[G].w.trans Over.tensorUnit_hom) d
  let w := unitAxes_comm G R
  obtain ⟨e⟩ := hP.exists_iso_pullback_rigidifiedPicardZeroUniversalBundle hR f
  let iA := transportNormalization (r := 𝟙 S) (unitAxes_comm H R) w wA
    (baseChangeSection_comp_pullbackSymmetry_hom_comp_whiskerLeft_left f)
    (by simp) (by simpa only [Category.id_comp] using Over.one_hom_left f)
    hR.rigidifiedPicardZeroUniversalBundle (unitAxisNormalization hR)
  let iB := transportNormalization (r := 𝟙 S) (unitAxes_comm G P) w wB
    (baseChangeSection_comp_pullbackSymmetry_hom_comp_baseChangeMap d (IsMonHom.one_hom d))
    (by simpa only [Category.id_comp] using Over.one_hom_left d) (by simp)
    hP.rigidifiedPicardZeroUniversalBundle (unitAxisNormalization hP)
  have h₁ : η[G].left ≫ G.hom = 𝟙 S := η[G].w.trans Over.tensorUnit_hom
  refine ⟨e, ?_⟩
  have hA : iA.iso.hom = (RigidifiedLineBundle.pullbackRigidification
      (baseChangeSection_comp_pullbackSymmetry_hom_comp_whiskerLeft_left f)
      hR.rigidifiedPicardZeroUniversalBundle.lineBundle.obj
      hR.rigidifiedPicardZeroUniversalBundleSecondAxisIso).hom :=
    congrArg Iso.hom (transportNormalization_iso ..)
  have hB : iB.iso.hom = (RigidifiedLineBundle.pullbackRigidification
      (baseChangeSection_comp_pullbackSymmetry_hom_comp_baseChangeMap d (IsMonHom.one_hom d))
      hP.rigidifiedPicardZeroUniversalBundle.lineBundle.obj
      hP.rigidifiedPicardZeroUniversalBundleSecondAxisIso).hom :=
    congrArg Iso.hom (transportNormalization_iso ..)
  exact (congrArg ((Scheme.Modules.pullback k[G,R]).map e.iso.hom ≫ ·) hB.symm).trans
    ((compareSecondAxis w h₁ hG e iA iB).trans hA)

local notation "Lₛ[" h "," A "]" =>
  universalRigidifiedLineBundleSwap h (rigidifiedPicardZeroFunctorι A)
    (rigidifiedPicardZeroUniversalBundle h) (mk_rigidifiedPicardZeroUniversalBundle h)

private def swapSecondAxis :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    let w : s[P,G] ≫ (pullbackSymmetry G.hom P.hom).hom = 𝟙 _ ≫ k[G,P] :=
      (Category.id_comp _).symm
    RigidifiedIso ((RigidifiedLineBundle.mk hP.rigidifiedPicardZeroUniversalBundle.lineBundle
      hP.rigidifiedPicardZeroUniversalBundleSecondAxisIso).pullback w) Lₛ[hP,G] := by
  letI := CommGrpObj.ofRepresentableBy P _ hP
  let L := hP.rigidifiedPicardZeroUniversalBundle
  let e := hP.universalRigidifiedLineBundleUnitIso (rigidifiedPicardZeroFunctorι G)
    L hP.mk_rigidifiedPicardZeroUniversalBundle
  let σ := (pullbackSymmetry G.hom P.hom).hom
  let j := graphSection (show G ⟶ Over.mk G.hom from 𝟙 G)
  let a := baseChangeMap G.hom (1 : G ⟶ P)
  let e₀ : (Scheme.Modules.pullback a).obj L.lineBundle.obj ≅
      𝟙_ (Limits.pullback G.hom G.hom : Scheme).Modules := e.iso
  let w := baseChangeSection_comp_pullbackSymmetry_hom (A := G) η[P]
  let w' : s[P,G] ≫ σ = 𝟙 _ ≫ k[G,P] := (Category.id_comp _).symm
  let α := hP.rigidifiedPicardZeroUniversalBundleSecondAxisIso
  have hα_iso : α = (pullbackCongr w).app L.lineBundle.obj ≪≫
      ((pullbackComp j a).app L.lineBundle.obj).symm ≪≫
      (Scheme.Modules.pullback j).mapIso e₀ ≪≫ pullbackObjUnitIso j := by
    simp only [α, rigidifiedPicardZeroUniversalBundleSecondAxisIso, unitAxisNormalization,
      RigidifiedIso.trans_iso, RigidifiedIso.pullbackCongr_iso, pullbackBaseCongr_iso,
      RigidifiedIso.symm_iso, RigidifiedIso.pullbackComp_iso, RigidifiedIso.pullback_iso,
      RigidifiedIso.pullbackTrivial_iso]
    -- Isolate the identity comparison left by transport along equal base maps.
    change (pullbackCongr w).app L.lineBundle.obj ≪≫ Iso.refl _ ≪≫
      ((pullbackComp j a).app L.lineBundle.obj).symm ≪≫
      (Scheme.Modules.pullback j).mapIso e₀ ≪≫ pullbackObjUnitIso j = _
    rw [Iso.refl_trans]
  have hrig : (RigidifiedLineBundle.pullbackRigidification w' L.lineBundle.obj α).hom =
      (RigidifiedLineBundle.pullbackRigidification w L.lineBundle.obj e₀).hom := by
    rw [hα_iso]
    exact pullbackRigidification_factor w L.lineBundle.obj e₀
  let M := Lₛ[hP,G]
  let hM : M.lineBundle.obj = (Scheme.Modules.pullback σ).obj L.lineBundle.obj :=
    (congrArg (·.obj) (hP.universalRigidifiedLineBundleSwap_lineBundle
      (rigidifiedPicardZeroFunctorι G) L hP.mk_rigidifiedPicardZeroUniversalBundle)).trans
      (InvertibleSheaf.pullback_obj_obj σ L.lineBundle)
  refine ⟨eqToIso hM.symm, ?_⟩
  -- Use the transport of the invertible sheaf to compare the two rigidifications.
  change (Scheme.Modules.pullback s[P,G]).map (eqToHom hM.symm) ≫ M.rigidification.hom =
    (RigidifiedLineBundle.pullbackRigidification w' L.lineBundle.obj α).hom
  have hMrig : M.rigidification.hom = (Scheme.Modules.pullback s[P,G]).map (eqToHom hM) ≫
      (RigidifiedLineBundle.pullbackRigidification w L.lineBundle.obj e₀).hom :=
    hP.universalRigidifiedLineBundleSwap_rigidification_hom (rigidifiedPicardZeroFunctorι G)
      L hP.mk_rigidifiedPicardZeroUniversalBundle
  rw [hMrig, ← Functor.map_comp_assoc]
  simp only [eqToHom_trans, eqToHom_refl, Functor.map_id, Category.id_comp]
  exact hrig.symm

/-- Pullback of the switched family of `H` along `f` is rigidified isomorphic to pullback
of the switched family of `G` along the dual of `f`. -/
theorem nonempty_rigidifiedIso_pullback_universalRigidifiedLineBundleSwap
    (f : G ⟶ H) [IsMonHom f] :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    letI := CommGrpObj.ofRepresentableBy R _ hR
    let d := hP.rigidifiedPicardZeroPullbackMap hR f
    letI := hP.isMonHom_rigidifiedPicardZeroPullbackMap hR f
    Nonempty (RigidifiedIso
      (Lₛ[hR,H].pullback (baseChangeSection_comp_baseChangeMap R.hom η[R].left _ f))
      (Lₛ[hP,G].pullback ((baseChangeSection_comp_whiskerLeft_left
        (η[R].w.trans Over.tensorUnit_hom) (η[P].w.trans Over.tensorUnit_hom) d
        (Over.one_hom_left d) G).trans (Category.id_comp _).symm))) := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let := CommGrpObj.ofRepresentableBy R _ hR
  let := hP.isMonHom_rigidifiedPicardZeroPullbackMap hR f
  apply RigidifiedLineBundleClass.mk_eq_mk_iff.mp
  apply RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
    (baseChangeSection_fst R.hom η[R].left (η[R].w.trans Over.tensorUnit_hom) G)
  have eH : Lₛ[hR,H].lineBundle =
      (InvertibleSheaf.pullback (pullbackSymmetry H.hom R.hom).hom).obj
        hR.rigidifiedPicardZeroUniversalBundle.lineBundle :=
    hR.universalRigidifiedLineBundleSwap_lineBundle (rigidifiedPicardZeroFunctorι H)
      hR.rigidifiedPicardZeroUniversalBundle hR.mk_rigidifiedPicardZeroUniversalBundle
  have eG : Lₛ[hP,G].lineBundle =
      (InvertibleSheaf.pullback (pullbackSymmetry G.hom P.hom).hom).obj
        hP.rigidifiedPicardZeroUniversalBundle.lineBundle :=
    hP.universalRigidifiedLineBundleSwap_lineBundle (rigidifiedPicardZeroFunctorι G)
      hP.rigidifiedPicardZeroUniversalBundle hP.mk_rigidifiedPicardZeroUniversalBundle
  simp only [RigidifiedLineBundleClass.toLineBundleClass_mk,
    RigidifiedLineBundle.pullback_lineBundle, ← LineBundleClass.pullback_mk,
    ← Over.pullbackLeftMap_def, Over.whiskerLeft_left, eH, eG, LineBundleClass.pullback_comp]
  rw [baseChangeMap_comp_pullbackSymmetry_hom, pullbackLeftMap_comp_pullbackSymmetry_hom,
    ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp]
  exact congrArg (LineBundleClass.pullback (pullbackSymmetry G.hom R.hom).hom)
    (hP.pullback_universalClass_dual hR f).symm

private def swappedUnitAxisNormalization :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    RigidifiedIso (Lₛ[hP,G].pullback (unitAxes_comm P G)) (.trivial η[P].left) := by
  letI := CommGrpObj.ofRepresentableBy P _ hP
  let L := hP.rigidifiedPicardZeroUniversalBundle
  let i := unitAxisNormalization hP
  let ws : s[P,G] ≫ (pullbackSymmetry G.hom P.hom).hom = 𝟙 _ ≫ k[G,P] :=
    (Category.id_comp _).symm
  let J := RigidifiedLineBundle.mk L.lineBundle i.iso
  let j := transportNormalization (r := 𝟙 S) (unitAxes_comm G P).symm (unitAxes_comm P G)
    ws (unitAxis_comp_pullbackSymmetry_hom G P) (by simp) (by simp) J (flipAxisNormalization _ L i)
  exact ((hP.swapSecondAxis.pullback (unitAxes_comm P G)).symm.trans j)

/-- The chosen unit-parameter trivialization of the switched family, transported from the
original scheme-unit trivialization. Compatibility at the common unit determines it when
all global functions on `P` come from the base. -/
def rigidifiedPicardZeroUniversalBundleSwapSecondAxisIso :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    (Scheme.Modules.pullback k[P,G]).obj Lₛ[hP,G].lineBundle.obj ≅ 𝟙_ P.left.Modules :=
  (hP.swappedUnitAxisNormalization).iso

/-- At the common unit, the second-axis trivialization of the switched family agrees with
its rigidification. -/
theorem rigidifiedPicardZeroUniversalBundleSwapSecondAxisIso_at_unit :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    (Scheme.Modules.pullback η[P].left).map
        hP.rigidifiedPicardZeroUniversalBundleSwapSecondAxisIso.hom ≫
      (pullbackObjUnitIso η[P].left).hom =
      (Lₛ[hP,G].pullback (unitAxes_comm P G)).rigidification.hom :=
  (hP.swappedUnitAxisNormalization).comm

/-- If functions on `P` come from the base, compatibility at the common unit determines
the second-axis trivialization of the switched family. -/
theorem rigidifiedPicardZeroUniversalBundleSwapSecondAxisIso_unique
    (hPtop : Function.Surjective P.hom.appTop) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    ∀ i : RigidifiedIso (Lₛ[hP,G].pullback (unitAxes_comm P G)) (.trivial η[P].left),
      i.iso = hP.rigidifiedPicardZeroUniversalBundleSwapSecondAxisIso := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  intro i
  exact congrArg RigidifiedIso.iso
    (RigidifiedLineBundle.rigidifiedIso_eq_of_autSubgroup_eq_bot _
      (RigidifiedLineBundle.autSubgroup_eq_bot_of_comp_eq_id _
        (η[P].w.trans Over.tensorUnit_hom) hPtop) i hP.swappedUnitAxisNormalization)

/-- The bidual comparison identifies the switched universal family with the pullback of the
bidual universal family and preserves both unit-axis trivializations if all global functions
on `P` come from the base. -/
theorem exists_iso_pullback_rigidifiedPicardZeroBidualMap_both_axes {Q : Over S}
    (hQ : letI := CommGrpObj.ofRepresentableBy P _ hP
      (rigidifiedPicardZeroFunctor P ⋙ forget CommGrpCat).RepresentableBy Q)
    (hPtop : Function.Surjective P.hom.appTop) :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    letI := CommGrpObj.ofRepresentableBy Q _ hQ
    let d := hP.rigidifiedPicardZeroBidualMap hQ
    let A := hQ.rigidifiedPicardZeroUniversalBundle.pullback
      (baseChangeSection_comp_baseChangeMap P.hom η[P].left _ d)
    ∃ e : RigidifiedIso A Lₛ[hP,G],
      (Scheme.Modules.pullback k[P,G]).map e.iso.hom ≫
          hP.rigidifiedPicardZeroUniversalBundleSwapSecondAxisIso.hom =
        (RigidifiedLineBundle.pullbackRigidification
          (baseChangeSection_comp_pullbackSymmetry_hom_comp_baseChangeMap d
            (hP.one_comp_rigidifiedPicardZeroBidualMap hQ))
          hQ.rigidifiedPicardZeroUniversalBundle.lineBundle.obj
          hQ.rigidifiedPicardZeroUniversalBundleSecondAxisIso).hom := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let := CommGrpObj.ofRepresentableBy Q _ hQ
  let d := hP.rigidifiedPicardZeroBidualMap hQ
  have hd := hP.one_comp_rigidifiedPicardZeroBidualMap hQ
  let wA := baseChangeSection_comp_baseChangeMap P.hom η[P].left
    (η[P].w.trans Over.tensorUnit_hom) d
  let w := unitAxes_comm P G
  obtain ⟨e⟩ := hP.nonempty_rigidifiedIso_pullback_rigidifiedPicardZeroBidualMap hQ
  let iA := transportNormalization (r := 𝟙 S) (unitAxes_comm P Q) w wA
    (baseChangeSection_comp_pullbackSymmetry_hom_comp_baseChangeMap d hd)
    (by simpa only [Category.id_comp, Over.comp_left] using congrArg Over.Hom.left hd) (by simp)
    hQ.rigidifiedPicardZeroUniversalBundle (hQ.unitAxisNormalization)
  have h₁ : η[P].left ≫ P.hom = 𝟙 S := η[P].w.trans Over.tensorUnit_hom
  have hA : iA.iso.hom = (RigidifiedLineBundle.pullbackRigidification
      (baseChangeSection_comp_pullbackSymmetry_hom_comp_baseChangeMap d hd)
      hQ.rigidifiedPicardZeroUniversalBundle.lineBundle.obj
      hQ.rigidifiedPicardZeroUniversalBundleSecondAxisIso).hom :=
    congrArg Iso.hom (transportNormalization_iso ..)
  exact ⟨e, (compareSecondAxis w h₁ hPtop e iA hP.swappedUnitAxisNormalization).trans hA⟩

end

end CategoryTheory.Functor.RepresentableBy
