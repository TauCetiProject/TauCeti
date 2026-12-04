/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sections

import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Factorization
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
import TauCeti.CategoryTheory.Monoidal.InvertibleObject

/-!
# Base ideals of sections of a line bundle

A family of sections of a line bundle has a common zero scheme whose ideal is the sum of
the images of evaluation on the dual bundle. This is the scheme-theoretic base ideal used
as the centre of a blowup resolving a linear system.

The construction and its pullback comparison are adapted from
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
`AlgebraicGeometry/CartierDivisor/ZeroDivisor.lean` and
`AlgebraicGeometry/VectorBundle/SectionZeroLocus.lean`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
  TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

universe u v

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X Y : Scheme.{u}} (L : InvertibleSheaf X)

/-- The ideal of the zero scheme of a section is the image of evaluation on the dual. -/
def zeroIdeal (s : Γ(L.obj, ⊤)) : X.IdealSheafData :=
  ((dualHomUnitEquiv L.obj).symm (L.obj.unitHomEquivTop.symm s)).imageIdealSheaf

/-- On an affine open, the zero ideal consists of functions obtained by evaluating local
functionals at the section. -/
theorem zeroIdeal_ideal (s : Γ(L.obj, ⊤)) (U : X.affineOpens) :
    (L.zeroIdeal s).ideal U =
      ((dualHomUnitEquiv L.obj).symm (L.obj.unitHomEquivTop.symm s)).imageIdeal U :=
  Hom.imageIdealSheaf_ideal _ _

/-- The base ideal of a family of sections is the sum of their zero ideals. -/
def baseIdeal {ι : Type v} (s : ι → Γ(L.obj, ⊤)) : X.IdealSheafData :=
  ⨆ i, L.zeroIdeal (s i)

/-- An empty family of sections cuts out the whole scheme. -/
@[simp]
theorem baseIdeal_of_isEmpty {ι : Type v} [IsEmpty ι] (s : ι → Γ(L.obj, ⊤)) :
    L.baseIdeal s = ⊥ := by simp [baseIdeal]

/-- The base ideal is the least ideal containing the image of evaluation at every section. -/
theorem baseIdeal_le_iff {ι : Type v} (s : ι → Γ(L.obj, ⊤)) (J : X.IdealSheafData) :
    L.baseIdeal s ≤ J ↔ ∀ i, L.zeroIdeal (s i) ≤ J :=
  iSup_le_iff

/-- On an affine open the base ideal is the sum of the images of the section functionals. -/
theorem baseIdeal_ideal {ι : Type v} (s : ι → Γ(L.obj, ⊤)) (U : X.affineOpens) :
    (L.baseIdeal s).ideal U =
      ⨆ i, ((dualHomUnitEquiv L.obj).symm (L.obj.unitHomEquivTop.symm (s i))).imageIdeal U := by
  simp only [baseIdeal, Scheme.IdealSheafData.ideal_iSup, iSup_apply, zeroIdeal_ideal]

/-- Pulling back a section pulls back its zero scheme as a closed subscheme. -/
theorem zeroIdeal_pullbackSections (f : Y ⟶ X) (s : Γ(L.obj, ⊤)) :
    ((InvertibleSheaf.pullback f).obj L).zeroIdeal (f.pullbackSections L.obj ⊤ s) =
      (L.zeroIdeal s).comap f := by
  let M := L.obj
  let t : 𝟙_ X.Modules ⟶ M := M.unitHomEquivTop.symm s
  let P := Scheme.Modules.pullback f
  let u := Scheme.Modules.pullbackObjUnitIso f
  let E : FiniteLocallyFreeSheaf X := ⟨M, ((toFiniteLocallyFree X).obj L).property⟩
  let e := (FiniteLocallyFreeSheaf.pullbackIhomIso E f).app (𝟙_ X.Modules) ≪≫
    (ihom (P.obj M)).mapIso u
  have ht : (P.obj M).unitHomEquivTop.symm (f.pullbackSections M ⊤ s) = u.inv ≫ P.map t := by
    apply (P.obj M).unitHomEquivTop.symm_apply_eq.mpr
    have h := (congrArg (((P.map t).app (f ⁻¹ᵁ ⊤)) ·)
      (f.pullbackObjUnitIso_inv_app_one)).trans
      (f.pullbackSections_naturality (𝟙_ X.Modules) ⊤ t (1 : Γ(X, ⊤)))
    exact ((unitHomEquivTop_apply _ _).trans (h.trans
      (congrArg (f.pullbackSections M ⊤) ((unitHomEquivTop_apply M t).symm.trans
        (M.unitHomEquivTop.apply_symm_apply s))))).symm
  let φ := (dualHomUnitEquiv M).symm t
  let φ' := (dualHomUnitEquiv (P.obj M)).symm (u.inv ≫ P.map t)
  have he : P.map φ ≫ u.hom = e.hom ≫ φ' := by
    simpa only [φ, φ', e, P, u, E, M,
      dualHomUnitEquiv_symm_apply, Iso.trans_hom, Iso.app_hom,
      FiniteLocallyFreeSheaf.pullbackIhomIso_hom, Functor.mapIso_hom, Category.assoc] using
      f.pullback_map_evaluation_comp_pullbackObjUnitIso_hom M t
  have : (P.obj ((ihom M).obj (𝟙_ X.Modules))).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback f _
  have hbase := φ.imageIdealSheaf_pullback f
  rw [he, Hom.imageIdealSheaf_comp_iso] at hbase
  -- The bundled pullback has the same underlying module as the module pullback.
  change ((dualHomUnitEquiv (P.obj M)).symm
    ((P.obj M).unitHomEquivTop.symm (f.pullbackSections M ⊤ s))).imageIdealSheaf =
    φ.imageIdealSheaf.comap f
  rw [ht]
  exact hbase

/-- The base scheme of a pulled-back family is the inverse image of the original base
scheme. The family on the source consists of the specified sections pulled back along the map. -/
theorem baseIdeal_pullbackSections {ι : Type v} (f : Y ⟶ X) (s : ι → Γ(L.obj, ⊤)) :
    ((InvertibleSheaf.pullback f).obj L).baseIdeal (fun i ↦ f.pullbackSections L.obj ⊤ (s i)) =
      (L.baseIdeal s).comap f := by
  simp only [baseIdeal, zeroIdeal_pullbackSections, (Scheme.IdealSheafData.map_gc f).l_iSup]

/-- The zero scheme is defined by the zero ideal exactly when the section is zero. -/
@[simp]
theorem zeroIdeal_eq_bot_iff (s : Γ(L.obj, ⊤)) : L.zeroIdeal s = ⊥ ↔ s = 0 := by
  rw [zeroIdeal, Hom.imageIdealSheaf_eq_bot_iff]
  let e := (dualHomUnitEquiv L.obj).trans L.obj.unitHomEquivTop
  have he : e 0 = 0 := by
    exact (congrArg L.obj.unitHomEquivTop (dualHomUnitEquiv_zero L.obj)).trans
      (unitHomEquivTop_zero L.obj)
  have hs : e.symm s = (dualHomUnitEquiv L.obj).symm (L.obj.unitHomEquivTop.symm s) := rfl
  rw [← hs]
  exact ⟨fun h ↦ (e.apply_symm_apply s).symm.trans ((congrArg e h).trans he),
    fun h ↦ e.injective ((e.apply_symm_apply s).trans (h.trans he.symm))⟩

/-- At each point, the support of the zero ideal detects vanishing in the residue field. -/
theorem notMem_support_zeroIdeal_iff (s : Γ(L.obj, ⊤)) (x : X) :
    x ∉ (L.zeroIdeal s).support ↔ x ∈ L.obj.nonvanishingLocus s := by
  let f := X.fromSpecResidueField x
  let I := L.zeroIdeal s
  have hf : x ∈ I.support ↔ (I.comap f).support = ⊤ := by
    rw [Scheme.IdealSheafData.support_comap, ← top_le_iff, IsMemLE.le_iff_mem_imp_mem]
    simp only [← SetLike.mem_coe, Closeds.coe_top, Set.mem_univ, true_implies,
      Closeds.coe_preimage, Set.mem_preimage, f, Scheme.fromSpecResidueField_apply]
    exact ⟨fun h _ ↦ h, fun h ↦ @h default⟩
  have hz : x ∈ I.support ↔ f.pullbackSections L.obj ⊤ s = 0 := by
    rw [hf, Scheme.IdealSheafData.support_eq_top_iff]
    exact ((L.zeroIdeal_pullbackSections f s).symm ▸
      (((InvertibleSheaf.pullback f).obj L).zeroIdeal_eq_bot_iff
        (f.pullbackSections L.obj ⊤ s)))
  rw [Scheme.Modules.mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ (Opens.mem_top x),
    Scheme.Hom.pullbackSectionsLE_top]
  exact not_congr hz

/-- The complement of the base scheme is the union of the nonvanishing loci. -/
theorem compl_support_baseIdeal {ι : Type v} (s : ι → Γ(L.obj, ⊤)) :
    (L.baseIdeal s).support.compl = ⨆ i, L.obj.nonvanishingLocus (s i) := by
  ext x
  rw [baseIdeal, Scheme.IdealSheafData.support_iSup]
  -- Use the closed and open set membership lemmas after removing the complement.
  change (¬ x ∈ (⨅ i, (L.zeroIdeal (s i)).support : Closeds X)) ↔
    x ∈ (⨆ i, L.obj.nonvanishingLocus (s i))
  simp only [Closeds.mem_iInf, not_forall, Opens.mem_iSup, L.notMem_support_zeroIdeal_iff]

/-- A family with unit base ideal generates the line bundle everywhere. -/
theorem baseIdeal_eq_top_iff {ι : Type v} (s : ι → Γ(L.obj, ⊤)) :
    L.baseIdeal s = ⊤ ↔ (⨆ i, L.obj.nonvanishingLocus (s i)) = ⊤ := by
  rw [← L.compl_support_baseIdeal, ← Scheme.IdealSheafData.support_eq_bot_iff]
  have hbot : (⊥ : Closeds X).compl = ⊤ := by
    ext x
    simp [Closeds.coe_compl]
  rw [← hbot, Closeds.compl_bijective.injective.eq_iff]

local instance {ι : Type u} :
    (SheafOfModules.free (R := X.ringCatSheaf) ι : X.Modules).IsQuasicoherent :=
  Scheme.Modules.isQuasicoherent_sigma (fun _ : ι ↦ 𝟙_ X.Modules)

/-- The base ideal is the image of the section evaluation map tensored by the dual line
bundle. The free sheaf has one generator for each member of the family. -/
theorem baseIdeal_eq_imageIdealSheaf {ι : Type u} (s : ι → Γ(L.obj, ⊤)) :
    let F : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) ι
    let D : X.Modules := (ihom L.obj).obj (𝟙_ X.Modules)
    let ev : F ⟶ L.obj := L.obj.freeHomEquiv.symm (fun i ↦ L.obj.sectionsEquivTop.symm (s i))
    let φ : F ⊗ D ⟶ 𝟙_ X.Modules := ev ▷ D ≫ (ihom.ev L.obj).app (𝟙_ X.Modules)
    L.baseIdeal s =
      @Hom.imageIdealSheaf X _ φ (Scheme.Modules.isQuasicoherent_tensorObj X F D) := by
  let D := (ihom L.obj).obj (𝟙_ X.Modules)
  let F : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) ι
  let j (i : ι) : 𝟙_ X.Modules ⟶ F := SheafOfModules.ιFree i
  have hfree : IsColimit (Cofan.mk F j) := SheafOfModules.isColimitFreeCofan ι
  have hcoprod := isColimitCofanMkObjOfIsColimit (tensorRight D) _ _ hfree
  let v (i : ι) := L.obj.sectionsEquivTop.symm (s i)
  let ev : F ⟶ L.obj := L.obj.freeHomEquiv.symm v
  let φ : F ⊗ D ⟶ 𝟙_ X.Modules := ev ▷ D ≫ (ihom.ev L.obj).app (𝟙_ X.Modules)
  have hqc (_ : ι) : ((tensorRight D).obj (𝟙_ X.Modules)).IsQuasicoherent :=
    inferInstanceAs ((𝟙_ X.Modules) ⊗ D).IsQuasicoherent
  refine Eq.trans ?_ (@Hom.imageIdealSheaf_eq_iSup_of_isColimit X _ _ φ ι _ hqc _ hcoprod).symm
  apply iSup_congr
  intro i
  have hi : j i ≫ ev = L.obj.unitHomEquivTop.symm (s i) := by
    apply L.obj.unitHomEquivTop.eq_symm_apply.mpr
    have h := (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply ev i).symm.trans
      (congrArg L.obj.unitHomEquiv.symm (congrFun (L.obj.freeHomEquiv.apply_symm_apply v) i))
    calc
      _ = L.obj.sectionsEquivTop (L.obj.unitHomEquiv (j i ≫ ev)) :=
        (unitHomEquivTop_apply L.obj _).trans
          (((sectionsEquivTop_apply L.obj _).trans
            (SheafOfModules.unitHomEquiv_apply_coe L.obj _ _)).symm)
      _ = L.obj.sectionsEquivTop (v i) := congrArg L.obj.sectionsEquivTop
        ((L.obj.unitHomEquiv.eq_symm_apply).mp h)
      _ = s i := L.obj.sectionsEquivTop.apply_symm_apply (s i)
  have heval : (dualHomUnitEquiv L.obj).symm (j i ≫ ev) =
      (λ_ D).inv ≫ (j i ▷ D) ≫ φ := by
    refine (dualHomUnitEquiv_symm_apply L.obj _).trans ?_
    -- The free sheaf is bundled in the category of scheme modules in `j`.
    erw [comp_whiskerRight, Category.assoc]
  exact (congrArg (fun f : D ⟶ 𝟙_ X.Modules ↦ f.imageIdealSheaf)
    ((congrArg (dualHomUnitEquiv L.obj).symm hi.symm).trans heval)).trans
      (Hom.imageIdealSheaf_comp_iso ((j i ▷ D) ≫ φ) (λ_ D).symm)

/-- The section evaluation factors through the tensor product of the base ideal and the line
bundle. The induced map onto the tensor product is surjective as a morphism of sheaves. -/
theorem exists_epi_baseIdealLift {ι : Type u} (s : ι → Γ(L.obj, ⊤)) :
    let F : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) ι
    let ev : F ⟶ L.obj := L.obj.freeHomEquiv.symm (fun i ↦ L.obj.sectionsEquivTop.symm (s i))
    let J := L.baseIdeal s
    ∃ q : F ⟶ J.sheaf ⊗ L.obj, Epi q ∧
      q ≫ J.sheafιUnit ▷ L.obj ≫ (λ_ L.obj).hom = ev := by
  let F : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) ι
  let ev : F ⟶ L.obj := L.obj.freeHomEquiv.symm (fun i ↦ L.obj.sectionsEquivTop.symm (s i))
  let D := (ihom L.obj).obj (𝟙_ X.Modules)
  let e : L.obj ⊗ D ≅ 𝟙_ X.Modules := L.evaluationDualIsoSheaf
  let T := tensorRightEquivalenceOfIso ((β_ D L.obj) ≪≫ e) e
  let φ : F ⊗ D ⟶ 𝟙_ X.Modules := ev ▷ D ≫ e.hom
  let J := L.baseIdeal s
  have he : (ihom.ev L.obj).app (𝟙_ X.Modules) = e.hom :=
    L.evaluationDualIsoSheaf_hom.symm
  have hJ : J = φ.imageIdealSheaf :=
    (L.baseIdeal_eq_imageIdealSheaf s).trans
      (congrArg (fun f : F ⊗ D ⟶ 𝟙_ X.Modules ↦ f.imageIdealSheaf)
        (congrArg (ev ▷ D ≫ ·) he))
  let p : F ⊗ D ⟶ J.sheaf :=
    φ.toImageIdealSheaf ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf hJ.symm)
  have hp : p ≫ J.sheafιUnit = φ := by
    dsimp only [p]
    rw [Category.assoc, Scheme.IdealSheafData.eqToHom_sheafιUnit hJ.symm,
      Scheme.IdealSheafData.sheafιUnit_def, φ.toImageIdealSheaf_ι]
  let q : F ⟶ J.sheaf ⊗ L.obj :=
    T.fullyFaithfulFunctor.preimage (p ≫ (T.counitIso.app J.sheaf).inv)
  have hq : q ▷ D = p ≫ (T.counitIso.app J.sheaf).inv :=
    T.fullyFaithfulFunctor.map_preimage _
  have : Epi (q ▷ D) := hq ▸ inferInstanceAs (Epi (p ≫ (T.counitIso.app J.sheaf).inv))
  refine ⟨q, T.functor.epi_of_epi_map (inferInstanceAs (Epi (q ▷ D))), ?_⟩
  apply T.functor.map_injective
  -- Apply the dual tensor functor, then identify the target with the structure sheaf.
  apply (cancel_mono e.hom).mp
  have hUnit : (λ_ L.obj).hom ▷ D ≫ e.hom = T.counitIso.hom.app (𝟙_ X.Modules) := by
    rw [tensorRightEquivalenceOfIso_counitIso_hom_app]
    monoidal
  -- Express the tensor functor on morphisms as right whiskering.
  change ((q ≫ J.sheafιUnit ▷ L.obj ≫ (λ_ L.obj).hom) ▷ D) ≫ e.hom = φ
  have hnat : (J.sheafιUnit ▷ L.obj ▷ D) ≫ T.counitIso.hom.app (𝟙_ X.Modules) =
      (T.counitIso.app J.sheaf).hom ≫ J.sheafιUnit :=
    T.counitIso.hom.naturality J.sheafιUnit
  calc
    _ = (q ▷ D) ≫ (J.sheafιUnit ▷ L.obj ▷ D) ≫ (λ_ L.obj).hom ▷ D ≫ e.hom := by
      rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc]
    _ = (p ≫ (T.counitIso.app J.sheaf).inv) ≫ (T.counitIso.app J.sheaf).hom ≫
        J.sheafιUnit := by
      rw [hq, hUnit, hnat]
      rfl
    _ = φ := by rw [Category.assoc, Iso.inv_hom_id_assoc, hp]

/-- A surjective section evaluation has unit base ideal. -/
theorem baseIdeal_eq_top_of_epi_sectionEvaluation {ι : Type u} (s : ι → Γ(L.obj, ⊤))
    (h : Epi (L.obj.freeHomEquiv.symm (fun i ↦ L.obj.sectionsEquivTop.symm (s i)))) :
    L.baseIdeal s = ⊤ := by
  let D := (ihom L.obj).obj (𝟙_ X.Modules)
  let F : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) ι
  let ev : F ⟶ L.obj := L.obj.freeHomEquiv.symm (fun i ↦ L.obj.sectionsEquivTop.symm (s i))
  let e : L.obj ⊗ D ≅ 𝟙_ X.Modules := L.evaluationDualIsoSheaf
  let T := tensorRightEquivalenceOfIso ((β_ D L.obj) ≪≫ e) e
  have : Epi ev := h
  have : Epi (ev ▷ D) := T.functor.map_epi ev
  exact (L.baseIdeal_eq_imageIdealSheaf s).trans
    ((congrArg (fun f : F ⊗ D ⟶ 𝟙_ X.Modules ↦ f.imageIdealSheaf)
      (congrArg (ev ▷ D ≫ ·) L.evaluationDualIsoSheaf_hom.symm)).trans
        (Hom.imageIdealSheaf_eq_top_of_epi (ev ▷ D ≫ e.hom)))

end TauCeti.AlgebraicGeometry.InvertibleSheaf
