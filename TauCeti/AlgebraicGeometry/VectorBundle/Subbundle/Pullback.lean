/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Subbundle
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.AffineSections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.LinearAlgebra.TensorProduct.Range

/-!
# Pullback of intersections of subbundles

On a reduced Jacobson scheme, two subbundles of a finite locally free module whose fibre
intersection has locally constant dimension at the closed points have a subbundle as their
intersection. The square of module sheaves defining this intersection is cartesian after every
scheme pullback. In particular the test scheme may be nonreduced. This uses the scalar extension
formula for the intersection on affine opens.

See Breuil–Hellmann–Schraen, *A local model for the trianguline variety and applications*,
Lemma 2.2.2.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData

universe u

variable {X Y : Scheme.{u}} {M : X.Modules}

section Affine

variable (g : Y ⟶ X) (U : X.affineOpens) (V : Y.affineOpens) (hVU : (V : Y.Opens) ≤ g ⁻¹ᵁ U)

variable [M.IsQuasicoherent] (D : M.AffineSubmoduleData)

/-- On the affine opens used to test the pullback square, the pulled-back inclusion is injective
and its image corresponds to the scalar extension of the given submodule. -/
private theorem pullback_ι_on_affine (hD : IsComplemented (D.submodule U)) :
    let : Algebra Γ(X, U) Γ(Y, V) := (g.appLE U V hVU).hom.toAlgebra
    Function.Injective ((sectionsFunctor (V : Y.Opens)).map ((pullback g).map D.ι)) ∧
      LinearMap.range ((sectionsFunctor (V : Y.Opens)).map ((pullback g).map D.ι)).hom =
        ((D.submodule U).baseChange Γ(Y, V)).map
          (g.pullbackSectionsLEEquiv M U V hVU).toLinearMap := by
  intro _
  let e := g.pullbackSectionsLEEquiv D.sheaf U V hVU
  let e' := g.pullbackSectionsLEEquiv M U V hVU
  let i := ((sectionsFunctor (U : X.Opens)).map D.ι).hom
  have hr : i.range = D.submodule U := D.range_sectionsFunctor_map_ι U
  have hinj := i.baseChange_injective_of_isComplemented (D.ι_app_injective U) (hr.symm ▸ hD)
    (A := Γ(Y, V))
  let j := ((sectionsFunctor (V : Y.Opens)).map ((pullback g).map D.ι)).hom
  have he : j.comp e.toLinearMap = e'.toLinearMap.comp (i.baseChange Γ(Y, V)) :=
    g.pullbackSectionsLEEquiv_naturality D.sheaf U V hVU D.ι
  refine ⟨fun x y hxy ↦ ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := e.surjective x
    obtain ⟨t, rfl⟩ := e.surjective y
    have hs := DFunLike.congr_fun he s
    have ht := DFunLike.congr_fun he t
    exact congrArg e (hinj (e'.injective (hs.symm.trans (hxy.trans ht))))
  · calc
      j.range = (j.comp e.toLinearMap).range :=
        (LinearMap.range_comp_of_range_eq_top j e.range).symm
      _ = (e'.toLinearMap.comp (i.baseChange Γ(Y, V))).range := congrArg LinearMap.range he
      _ = _ := by
        rw [LinearMap.range_comp, LinearMap.range_baseChange, hr]
        rfl

end Affine

section Intersection

open TauCeti.AlgebraicGeometry

variable [IsReduced X] [JacobsonSpace X] {E : FiniteLocallyFreeSheaf X}
  {D₁ D₂ : E.obj.AffineSubmoduleData} {a : X → ℕ} (ha : IsLocallyConstant a) (g : Y ⟶ X)

include ha in
/-- On each affine chart of a test scheme, the pulled-back intersection is the pullback of the
two inclusions on modules of sections. -/
private theorem isPullback_app_inf (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : (V : Y.Opens) ≤ g ⁻¹ᵁ U) (hD₁ : IsComplemented (D₁.submodule U))
    (hD₂ : IsComplemented (D₂.submodule U)) (h : D₁.FinrankFiberInfEq D₂ a U) :
    let F := pullback g ⋙ sectionsFunctor (V : Y.Opens)
    IsPullback (F.map (D₁.infFst D₂)) (F.map (D₁.infSnd D₂))
      (F.map D₁.ι) (F.map D₂.ι) := by
  let F := pullback g ⋙ sectionsFunctor (V : Y.Opens)
  let : Algebra Γ(X, U) Γ(Y, V) := (g.appLE U V hVU).hom.toAlgebra
  obtain ⟨hinj₁, hRan₁⟩ := pullback_ι_on_affine g U V hVU D₁ hD₁
  obtain ⟨hinj₂, hRan₂⟩ := pullback_ι_on_affine g U V hVU D₂ hD₂
  obtain ⟨hinj, hRan⟩ := pullback_ι_on_affine g U V hVU (D₁ ⊓ D₂)
    (isComplemented_submodule_inf ha hD₁ hD₂ h)
  let e := g.pullbackSectionsLEEquiv E.obj U V hVU
  have hMeet : (F.map (D₁ ⊓ D₂).ι).hom.range =
      (F.map D₁.ι).hom.range ⊓ (F.map D₂.ι).hom.range := calc
    _ = _ := hRan
    _ = _ := congrArg (fun P ↦ P.map e.toLinearMap)
      (baseChange_submodule_inf ha hD₁ hD₂ h Γ(Y, V))
    _ = _ := Submodule.map_inf e.toLinearMap e.injective
    _ = _ := congrArg₂ (· ⊓ ·) hRan₁.symm hRan₂.symm
  have hl : F.map (D₁.infFst D₂) ≫ F.map D₁.ι = F.map (D₁ ⊓ D₂).ι := by
    rw [← Functor.map_comp, infFst_ι]
  have hr : F.map (D₁.infSnd D₂) ≫ F.map D₂.ι = F.map (D₁ ⊓ D₂).ι := by
    rw [← Functor.map_comp, infSnd_ι]
  let G := CategoryTheory.forget (ModuleCat Γ(Y, V))
  have w := hl.trans hr.symm
  refine IsPullback.of_map G w ((Types.isPullback_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩)
  · exact (G.map_comp _ _).symm.trans ((G.congr_map w).trans (G.map_comp _ _))
  · intro s t hst
    exact hinj ((ConcreteCategory.congr_hom hl s).symm.trans
      ((congrArg _ hst.1).trans (ConcreteCategory.congr_hom hl t)))
  · intro s t hst
    have hs : (F.map D₁.ι) s ∈ LinearMap.range (F.map (D₁ ⊓ D₂).ι).hom := by
      exact hMeet.symm ▸ ⟨⟨s, rfl⟩, ⟨t, hst.symm⟩⟩
    obtain ⟨z, hz⟩ := hs
    exact ⟨z, hinj₁ ((ConcreteCategory.congr_hom hl z).trans hz),
      hinj₂ ((ConcreteCategory.congr_hom hr z).trans (hz.trans hst))⟩

include ha in
/-- On a reduced Jacobson base, a locally constant dimension for the intersection on closed
fibres implies that the intersection square remains cartesian under arbitrary scheme pullback. -/
theorem isPullback_pullback_map_inf (h₁ : D₁.IsLocallySplit) (h₂ : D₂.IsLocallySplit)
    (h : ∀ U, D₁.FinrankFiberInfEq D₂ a U) :
    IsPullback ((pullback g).map (D₁.infFst D₂)) ((pullback g).map (D₁.infSnd D₂))
      ((pullback g).map D₁.ι) ((pullback g).map D₂.ι) := by
  have w : CommSq ((pullback g).map (D₁.infFst D₂)) ((pullback g).map (D₁.infSnd D₂))
      ((pullback g).map D₁.ι) ((pullback g).map D₂.ι) := ⟨by simp only [← Functor.map_comp,
        infFst_ι, infSnd_ι]⟩
  let c := Limits.pullback.lift _ _ w.w
  let ι := {UV : X.affineOpens × Y.affineOpens // (UV.2 : Y.Opens) ≤ g ⁻¹ᵁ UV.1}
  let B (i : ι) : Y.Opens := i.val.2
  have hb : TopologicalSpace.Opens.IsBasis (Set.range B) := by
    refine TopologicalSpace.Opens.isBasis_iff_nbhd.mpr fun {W y} hy ↦ ?_
    obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset
      (U := (⊤ : X.Opens)) (x := g y) trivial
    obtain ⟨V, hV, hyV, hVW⟩ := exists_isAffineOpen_mem_and_subset
      (U := W ⊓ g ⁻¹ᵁ U) ⟨hy, hyU⟩
    exact ⟨V, ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), hVW.trans inf_le_right⟩, rfl⟩, hyV,
      hVW.trans inf_le_left⟩
  have : IsIso c := Hom.isIso_of_isBasis c hb fun ⟨⟨U, V⟩, hVU⟩ ↦ by
    let F := sectionsFunctor (V : Y.Opens)
    have hP := (IsPullback.of_hasPullback ((pullback g).map D₁.ι)
      ((pullback g).map D₂.ι)).map F
    have hQ := isPullback_app_inf ha g U V hVU
      (isLocallySplit_iff.mp h₁ U) (isLocallySplit_iff.mp h₂ U) (h U)
    let e := hQ.isoIsPullback _ _ hP
    have hc : e.hom = F.map c := by
      apply hP.hom_ext
      · exact (hQ.isoIsPullback_hom_fst _ _ hP).trans
          ((F.map_comp c _).symm.trans
            (F.congr_map (Limits.pullback.lift_fst _ _ w.w))).symm
      · exact (hQ.isoIsPullback_hom_snd _ _ hP).trans
          ((F.map_comp c _).symm.trans
            (F.congr_map (Limits.pullback.lift_snd _ _ w.w))).symm
    have : IsIso (F.map c) := hc ▸ inferInstanceAs (IsIso e.hom)
    rw [← forget₂_map_sectionsFunctor_map]
    exact Functor.map_isIso (forget₂ _ AddCommGrpCat) (F.map c)
  exact IsPullback.of_iso_pullback w (asIso c) (Limits.pullback.lift_fst _ _ _)
    (Limits.pullback.lift_snd _ _ _)

end Intersection

end AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData
