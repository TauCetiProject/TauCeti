/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.Affine.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Restriction-of-scalars comparison for global sections on an affine formal completion

For a finitely generated ideal `J` of a commutative ring `R` with `R ⧸ J` Noetherian, the inverse
functor of `coherentFormalModuleEquivSpecOfFG J fg` takes global sections over the completed ring
`AdicCompletion J R`. This file constructs the natural isomorphism
`coherentFormalModuleEquivSpecOfFGInverseCompRestrictScalarsIso` identifying the underlying
`R`-module (via `ModuleCat.restrictScalars (algebraMap R (AdicCompletion J R))`) with
`specSectionsLim J`, together with the explicit formulas on level-`n` limit projections and the
underlying levelwise tower comparison `specSectionsTowerNatIsoCompletion`.

## Main definitions

* `specSectionsTowerNatIsoCompletion`:
  natural isomorphism comparing `specSectionsTower J` with the global-section tower over
  `AdicCompletion J R` after restricting scalars.
* `coherentFormalModuleEquivSpecOfFGInverseCompRestrictScalarsIso`:
  natural isomorphism between the restricted-scalars inverse of `coherentFormalModuleEquivSpecOfFG`
  and `specSectionsLim J`.

## Main results

* `specSectionsTowerNatIsoCompletion_hom_app_app`
* `coherentFormalModuleEquivSpecOfFGInverseCompRestrictScalarsIso_inv_app_limπ`
* `coherentFormalModuleEquivSpecOfFGInverseCompRestrictScalarsIso_hom_app_limπ`
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AdicThickeningSystem

universe u

namespace AlgebraicGeometry.Scheme.formalCompletion

noncomputable section

variable {R : Type u} [CommRing R]

private def pullbackCompletionIso (J : Ideal R) (fg : J.FG) :
    CoherentFormalModule.pullback (specIso J).inv ⋙
        CoherentFormalModule.pullback (Spf.completionIso J fg).hom ≅
      CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv :=
  CoherentFormalModule.pullbackComp (Spf.completionIso J fg).hom (specIso J).inv ≪≫
    CoherentFormalModule.pullbackCongr (specIsoSpfCompletion_inv J fg).symm

private def specSectionsTowerCompletionLevelHom (J : Ideal R) (fg : J.FG)
    (M : CoherentFormalModule ((Spec (CommRingCat.of R)).formalCompletion
      (IdealSheafData.ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom)))) (n : ℕ) :
    ((specSectionsTower J).obj M).obj (op n) ⟶
      (ModuleCat.restrictScalars (algebraMap R (AdicCompletion J R))).obj
        (((CoherentFormalModule.sectionsTower (AdicRing.completion J fg).ideal).obj
          ((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).obj M)).obj (op n)) :=
  let φ := algebraMap R (AdicCompletion J R)
  let A := AdicRing.completion J fg
  let hH : J ^ (n + 1) ≤ (A.ideal ^ (n + 1)).comap φ :=
    (Ideal.pow_right_mono Ideal.le_comap_map (n + 1)).trans (Ideal.le_comap_pow _ (n + 1))
  let φₙ : CommRingCat.of (R ⧸ J ^ (n + 1)) ⟶ CommRingCat.of (A.carrier ⧸ A.ideal ^ (n + 1)) :=
    CommRingCat.ofHom (Ideal.quotientMap (A.ideal ^ (n + 1)) φ hH)
  let eM :=
    (Scheme.Modules.pullbackCongr (Spf.completionIso_hom_app J fg n).symm).hom.app
        (((CoherentFormalModule.pullback (specIso J).inv).obj M).obj n) ≫
      ((pullbackCompletionIso J fg).hom.app M).app n
  ((ModuleCat.restrictScalars (Ideal.Quotient.mk (J ^ (n + 1)))).map
      (CommRingCat.Hom.moduleSpecΓPullbackAdjoint φₙ eM) ≫
    (ModuleCat.restrictScalarsComp'App (Ideal.Quotient.mk (J ^ (n + 1))) φₙ.hom
      ((Ideal.Quotient.mk (A.ideal ^ (n + 1))).comp φ)
      (Ideal.quotientMap_comp_mk hH).symm _).inv) ≫
    (ModuleCat.restrictScalarsComp'App φ (Ideal.Quotient.mk (A.ideal ^ (n + 1)))
      ((Ideal.Quotient.mk (A.ideal ^ (n + 1))).comp φ) rfl _).hom

private lemma specSectionsTowerCompletionLevelHom_apply (J : Ideal R) (fg : J.FG)
    (M : CoherentFormalModule ((Spec (CommRingCat.of R)).formalCompletion
      (IdealSheafData.ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom)))) (n : ℕ)
    (m : ((specSectionsTower J).obj M).obj (op n)) :
    specSectionsTowerCompletionLevelHom J fg M n m =
      moduleSpecΓFunctor.map (((pullbackCompletionIso J fg).hom.app M).app n)
        (moduleSpecΓFunctor.map
          ((Scheme.Modules.pullbackPushforwardAdjunction
            ((Spf.completionIso J fg).hom.app n)).unit.app
            (((CoherentFormalModule.pullback (specIso J).inv).obj M).obj n))
          m) := by
  refine (CommRingCat.Hom.moduleSpecΓPullbackAdjoint_apply _ _ m).trans ?_
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (moduleSpecΓFunctor.map_comp _
    (((pullbackCompletionIso J fg).hom.app M).app n))) _).trans ?_
  refine congrArg (moduleSpecΓFunctor.map (((pullbackCompletionIso J fg).hom.app M).app n)) ?_
  exact Scheme.Modules.pullbackCongr_hom_app_unit_app (Spf.completionIso_hom_app J fg n).symm
    (((CoherentFormalModule.pullback (specIso J).inv).obj M).obj n) m

private instance (J : Ideal R) (fg : J.FG)
    (M : CoherentFormalModule ((Spec (CommRingCat.of R)).formalCompletion
      (IdealSheafData.ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom)))) (n : ℕ) :
    IsIso (specSectionsTowerCompletionLevelHom J fg M n) := by
  let φ := algebraMap R (AdicCompletion J R)
  let A := AdicRing.completion J fg
  let hH : J ^ (n + 1) ≤ (A.ideal ^ (n + 1)).comap φ :=
    (Ideal.pow_right_mono Ideal.le_comap_map (n + 1)).trans (Ideal.le_comap_pow _ (n + 1))
  let φₙ : CommRingCat.of (R ⧸ J ^ (n + 1)) ⟶ CommRingCat.of (A.carrier ⧸ A.ideal ^ (n + 1)) :=
    CommRingCat.ofHom (Ideal.quotientMap (A.ideal ^ (n + 1)) φ hH)
  let N : (Spec (CommRingCat.of (R ⧸ J ^ (n + 1)))).Modules :=
    ((CoherentFormalModule.pullback (specIso J).inv).obj M).obj n
  let eM :=
    (Scheme.Modules.pullbackCongr (Spf.completionIso_hom_app J fg n).symm).hom.app N ≫
      ((pullbackCompletionIso J fg).hom.app M).app n
  have : IsIso (Spec.map φₙ) := by
    rw [← Spf.completionIso_hom_app J fg n]
    exact AdicThickeningSystem.isIso_app_of_isIso (Spf.completionIso J fg).hom n
  have : (Scheme.Modules.pullback (Spec.map φₙ)).IsEquivalence :=
    Scheme.Modules.isEquivalence_pullback (Spec.map φₙ)
  have : IsIso (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φₙ)).unit :=
    Adjunction.unit_isIso_of_L_fully_faithful _
  have hunit_bij : Function.Bijective
      (moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φₙ)).unit.app N)) :=
    ConcreteCategory.bijective_of_isIso _
  have h1 : IsIso
      ((Scheme.Modules.pullbackCongr (Spf.completionIso_hom_app J fg n).symm).hom.app N) :=
    ((Scheme.Modules.pullbackCongr (Spf.completionIso_hom_app J fg n).symm).app N).isIso_hom
  have h2 : IsIso (((pullbackCompletionIso J fg).hom.app M).app n) :=
    @CoherentFormalModule.isIso_app_of_isIso _ _ _ ((pullbackCompletionIso J fg).hom.app M)
      ((pullbackCompletionIso J fg).app M).isIso_hom n
  have h_eM : IsIso eM := @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
  have h_map : IsIso (moduleSpecΓFunctor.map eM) :=
    @Functor.map_isIso _ _ _ _ _ _ moduleSpecΓFunctor eM h_eM
  have he_bij : Function.Bijective (moduleSpecΓFunctor.map eM) :=
    @ConcreteCategory.bijective_of_isIso _ _ _ _ _ _ _ _ (moduleSpecΓFunctor.map eM) h_map
  have h_adj : IsIso (CommRingCat.Hom.moduleSpecΓPullbackAdjoint φₙ eM) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    have hfun : ⇑(CommRingCat.Hom.moduleSpecΓPullbackAdjoint φₙ eM) =
        ⇑(moduleSpecΓFunctor.map eM) ∘
          ⇑(moduleSpecΓFunctor.map
            ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φₙ)).unit.app N)) := by
      ext m
      exact CommRingCat.Hom.moduleSpecΓPullbackAdjoint_apply φₙ eM m
    rw [hfun]
    exact he_bij.comp hunit_bij
  exact @IsIso.comp_isIso _ _ _ _ _ _ _
    (@IsIso.comp_isIso _ _ _ _ _ _ _
      (@Functor.map_isIso _ _ _ _ _ _ (ModuleCat.restrictScalars (Ideal.Quotient.mk (J ^ (n + 1))))
        (CommRingCat.Hom.moduleSpecΓPullbackAdjoint φₙ eM) h_adj)
      (Iso.isIso_inv _))
    (Iso.isIso_hom _)

private lemma specSectionsTowerCompletionLevelHom_succ (J : Ideal R) (fg : J.FG)
    (M : CoherentFormalModule ((Spec (CommRingCat.of R)).formalCompletion
      (IdealSheafData.ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom)))) (m : ℕ) :
    (((specSectionsTower J).obj M).map (homOfLE (Nat.le_succ m)).op) ≫
        specSectionsTowerCompletionLevelHom J fg M m =
      specSectionsTowerCompletionLevelHom J fg M (m + 1) ≫
        (ModuleCat.restrictScalars (algebraMap R (AdicCompletion J R))).map
          (((CoherentFormalModule.sectionsTower (AdicRing.completion J fg).ideal).obj
            ((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).obj M)).map
            (homOfLE (Nat.le_succ m)).op) := by
  ext x
  let M₀ := (CoherentFormalModule.pullback (specIso J).inv).obj M
  let M₁ := (CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).obj M
  let e := (pullbackCompletionIso J fg).hom.app M
  let F := (specSectionsTower J).obj M
  let G := (CoherentFormalModule.sectionsTower (AdicRing.completion J fg).ideal).obj M₁
  let x' : Γ(M₀.obj (m + 1), ⊤) := x
  have hL : (F.map (homOfLE (Nat.le_succ m)).op ≫
        specSectionsTowerCompletionLevelHom J fg M m) x =
      (e.app m).app ⊤ (((Spf.completionIso J fg).hom.app m).pullbackSections (M₀.obj m) ⊤
        ((M₀.transitionIso m).hom.app ⊤
          (((spf J).ι m).pullbackSections (M₀.obj (m + 1)) ⊤ x'))) := by
    rw [Scheme.Hom.pullbackSections_apply ((Spf.completionIso J fg).hom.app m) (M₀.obj m) ⊤,
      Scheme.Hom.pullbackSections_apply ((spf J).ι m) (M₀.obj (m + 1)) ⊤]
    exact (congrArg (specSectionsTowerCompletionLevelHom J fg M m)
      (LinearMap.congr_fun (TauCeti.ModuleTower.transition_def F m).symm x)).trans
      ((specSectionsTowerCompletionLevelHom_apply J fg M m (F.transition m x)).trans
        (congrArg (fun z ↦ (e.app m).app ⊤
            (((Scheme.Modules.pullbackPushforwardAdjunction
              ((Spf.completionIso J fg).hom.app m)).unit.app (M₀.obj m)).app ⊤ z))
          (CoherentFormalModule.sectionsTower_obj_transition_apply J M₀ m x)))
  have hR : (specSectionsTowerCompletionLevelHom J fg M (m + 1) ≫
        (ModuleCat.restrictScalars (algebraMap R (AdicCompletion J R))).map
          (G.map (homOfLE (Nat.le_succ m)).op)) x =
      (M₁.transitionIso m).hom.app ⊤
        (((Spf (AdicRing.completion J fg)).ι m).pullbackSections (M₁.obj (m + 1)) ⊤
          ((e.app (m + 1)).app ⊤
            (((Spf.completionIso J fg).hom.app (m + 1)).pullbackSections
              (M₀.obj (m + 1)) ⊤ x'))) := by
    rw [Scheme.Hom.pullbackSections_apply
        ((Spf (AdicRing.completion J fg)).ι m) (M₁.obj (m + 1)) ⊤,
      Scheme.Hom.pullbackSections_apply
        ((Spf.completionIso J fg).hom.app (m + 1)) (M₀.obj (m + 1)) ⊤]
    exact (LinearMap.congr_fun (TauCeti.ModuleTower.transition_def G m).symm _).trans
      ((CoherentFormalModule.sectionsTower_obj_transition_apply
          (AdicRing.completion J fg).ideal M₁ m _).trans
        (congrArg (fun z ↦ (M₁.transitionIso m).hom.app ⊤
            (((Scheme.Modules.pullbackPushforwardAdjunction
              ((Spf (AdicRing.completion J fg)).ι m)).unit.app (M₁.obj (m + 1))).app ⊤ z))
          (specSectionsTowerCompletionLevelHom_apply J fg M (m + 1) x)))
  have hnat :
      ((Scheme.Modules.pullbackCompIsoOfCommSq
          ⟨(Spf.completionIso J fg).hom.naturality m⟩).hom.app (M₀.obj (m + 1)) ≫
        (Scheme.Modules.pullback ((Spf.completionIso J fg).hom.app m)).map
          (M₀.transitionIso m).hom) ≫ e.app m =
      (Scheme.Modules.pullback ((Spf (AdicRing.completion J fg)).ι m)).map (e.app (m + 1)) ≫
        (M₁.transitionIso m).hom := by
    rw [← CoherentFormalModule.pullback_obj_transitionIso_hom]
    exact (e.naturality m).symm
  exact hL.trans ((Scheme.Hom.pullbackSections_square ⟨(Spf.completionIso J fg).hom.naturality m⟩
    (M₀.transitionIso m).hom (M₁.transitionIso m).hom (e.app m) (e.app (m + 1)) hnat x').trans
    hR.symm)

private def specSectionsTowerIsoCompletion (J : Ideal R) (fg : J.FG)
    (M : CoherentFormalModule ((Spec (CommRingCat.of R)).formalCompletion
      (IdealSheafData.ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom)))) :
    (specSectionsTower J).obj M ≅
      (CoherentFormalModule.sectionsTower (AdicRing.completion J fg).ideal).obj
          ((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).obj M) ⋙
        ModuleCat.restrictScalars (algebraMap R (AdicCompletion J R)) :=
  let hom : (specSectionsTower J).obj M ⟶
      (CoherentFormalModule.sectionsTower (AdicRing.completion J fg).ideal).obj
          ((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).obj M) ⋙
        ModuleCat.restrictScalars (algebraMap R (AdicCompletion J R)) :=
    NatTrans.ofOpSequence (specSectionsTowerCompletionLevelHom J fg M)
      (specSectionsTowerCompletionLevelHom_succ J fg M)
  haveI : ∀ n, IsIso (hom.app n) := fun ⟨n⟩ ↦ by
    dsimp only [hom]
    rw [NatTrans.ofOpSequence_app]
    infer_instance
  haveI : IsIso hom := NatIso.isIso_of_isIso_app hom
  asIso hom

private lemma specSectionsTowerCompletionLevelHom_adjoint_naturality (J : Ideal R) (fg : J.FG)
    {M N : CoherentFormalModule ((Spec (CommRingCat.of R)).formalCompletion
      (IdealSheafData.ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom)))} (f : M ⟶ N)
    (n : ℕ) :
    let φ := algebraMap R (AdicCompletion J R)
    let A := AdicRing.completion J fg
    let hH : J ^ (n + 1) ≤ (A.ideal ^ (n + 1)).comap φ :=
      (Ideal.pow_right_mono Ideal.le_comap_map (n + 1)).trans (Ideal.le_comap_pow _ (n + 1))
    let φₙ : CommRingCat.of (R ⧸ J ^ (n + 1)) ⟶ CommRingCat.of (A.carrier ⧸ A.ideal ^ (n + 1)) :=
      CommRingCat.ofHom (Ideal.quotientMap (A.ideal ^ (n + 1)) φ hH)
    let g := ((CoherentFormalModule.pullback (specIso J).inv).map f).app n
    let g' := ((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).map f).app n
    let e (X) :=
      (Scheme.Modules.pullbackCongr (Spf.completionIso_hom_app J fg n).symm).hom.app
          (((CoherentFormalModule.pullback (specIso J).inv).obj X).obj n) ≫
        ((pullbackCompletionIso J fg).hom.app X).app n
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (J ^ (n + 1)))).map
        (moduleSpecΓFunctor.map g) ≫
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (J ^ (n + 1)))).map
          (CommRingCat.Hom.moduleSpecΓPullbackAdjoint φₙ (e N)) ≫
        (ModuleCat.restrictScalarsComp'App (Ideal.Quotient.mk (J ^ (n + 1))) φₙ.hom
          ((Ideal.Quotient.mk (A.ideal ^ (n + 1))).comp φ)
          (Ideal.quotientMap_comp_mk hH).symm _).inv) =
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (J ^ (n + 1)))).map
          (CommRingCat.Hom.moduleSpecΓPullbackAdjoint φₙ (e M)) ≫
        (ModuleCat.restrictScalarsComp'App (Ideal.Quotient.mk (J ^ (n + 1))) φₙ.hom
          ((Ideal.Quotient.mk (A.ideal ^ (n + 1))).comp φ)
          (Ideal.quotientMap_comp_mk hH).symm _).inv) ≫
        (ModuleCat.restrictScalars ((Ideal.Quotient.mk (A.ideal ^ (n + 1))).comp φ)).map
          (moduleSpecΓFunctor.map g') := by
  intro φ A hH φₙ g g' e
  refine ((CommRingCat.Hom.restrictScalars_moduleSpecΓPullbackAdjoint_naturality_iff φₙ
    (Ideal.Quotient.mk (J ^ (n + 1))) ((Ideal.Quotient.mk (A.ideal ^ (n + 1))).comp φ)
    (Ideal.quotientMap_comp_mk hH).symm
    (hN₁ := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation
      (((CoherentFormalModule.pullback (specIso J).inv).obj M).obj n))
    (e M) (e N) g g').2 ?_).symm
  have hnat_congr :=
    (Scheme.Modules.pullbackCongr (Spf.completionIso_hom_app J fg n).symm).hom.naturality g
  have hnat_pc := congrArg (·.app n) ((pullbackCompletionIso J fg).hom.naturality f)
  dsimp only [Functor.comp_map, CoherentFormalModule.comp_app,
    CoherentFormalModule.pullback_map_app] at hnat_pc
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ((pullbackCompletionIso J fg).hom.app N).app n) hnat_congr).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hnat_pc).trans (Category.assoc _ _ _).symm)))

private lemma specSectionsTowerCompletionLevelHom_naturality (J : Ideal R) (fg : J.FG)
    {M N : CoherentFormalModule ((Spec (CommRingCat.of R)).formalCompletion
      (IdealSheafData.ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom)))} (f : M ⟶ N)
    (n : ℕ) :
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (J ^ (n + 1)))).map
        (moduleSpecΓFunctor.map (((CoherentFormalModule.pullback (specIso J).inv).map f).app n)) ≫
      specSectionsTowerCompletionLevelHom J fg N n =
      specSectionsTowerCompletionLevelHom J fg M n ≫
        (ModuleCat.restrictScalars (algebraMap R (AdicCompletion J R))).map
          (((CoherentFormalModule.sectionsTower (AdicRing.completion J fg).ideal).map
            ((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).map f)).app
            (op n)) := by
  let φ := algebraMap R (AdicCompletion J R)
  let A := AdicRing.completion J fg
  let hH : J ^ (n + 1) ≤ (A.ideal ^ (n + 1)).comap φ :=
    (Ideal.pow_right_mono Ideal.le_comap_map (n + 1)).trans (Ideal.le_comap_pow _ (n + 1))
  let φₙ : CommRingCat.of (R ⧸ J ^ (n + 1)) ⟶ CommRingCat.of (A.carrier ⧸ A.ideal ^ (n + 1)) :=
    CommRingCat.ofHom (Ideal.quotientMap (A.ideal ^ (n + 1)) φ hH)
  let g := ((CoherentFormalModule.pullback (specIso J).inv).map f).app n
  let g' := ((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).map f).app n
  let e (X) :=
    (Scheme.Modules.pullbackCongr (Spf.completionIso_hom_app J fg n).symm).hom.app
        (((CoherentFormalModule.pullback (specIso J).inv).obj X).obj n) ≫
      ((pullbackCompletionIso J fg).hom.app X).app n
  let adj (X) :=
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (J ^ (n + 1)))).map
        (CommRingCat.Hom.moduleSpecΓPullbackAdjoint φₙ (e X)) ≫
      (ModuleCat.restrictScalarsComp'App (Ideal.Quotient.mk (J ^ (n + 1))) φₙ.hom
        ((Ideal.Quotient.mk (A.ideal ^ (n + 1))).comp φ)
        (Ideal.quotientMap_comp_mk hH).symm _).inv
  let c (X) :=
    (ModuleCat.restrictScalarsComp'App φ (Ideal.Quotient.mk (A.ideal ^ (n + 1)))
      ((Ideal.Quotient.mk (A.ideal ^ (n + 1))).comp φ) rfl
      (moduleSpecΓFunctor.obj
        (((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).obj X).obj n))).hom
  have hadj := specSectionsTowerCompletionLevelHom_adjoint_naturality J fg f n
  have hnat_c :=
    ModuleCat.restrictScalarsComp'App_hom_naturality φ (Ideal.Quotient.mk (A.ideal ^ (n + 1)))
      ((Ideal.Quotient.mk (A.ideal ^ (n + 1))).comp φ) rfl (moduleSpecΓFunctor.map g')
  have hR_app :
      ((CoherentFormalModule.sectionsTower (AdicRing.completion J fg).ideal).map
          ((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).map f)).app (op n) =
        (ModuleCat.restrictScalars (Ideal.Quotient.mk (A.ideal ^ (n + 1)))).map
          (moduleSpecΓFunctor.map g') :=
    rfl
  change (ModuleCat.restrictScalars (Ideal.Quotient.mk (J ^ (n + 1)))).map
      (moduleSpecΓFunctor.map g) ≫ (adj N ≫ c N) =
    (adj M ≫ c M) ≫ (ModuleCat.restrictScalars φ).map
      (((CoherentFormalModule.sectionsTower A.ideal).map
        ((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).map f)).app (op n))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ c N) hadj).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (adj M ≫ ·) hnat_c.symm).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg ((adj M ≫ c M) ≫ (ModuleCat.restrictScalars φ).map ·) hR_app.symm)))))

private lemma specSectionsTowerIsoCompletion_naturality (J : Ideal R) (fg : J.FG)
    {M N : CoherentFormalModule ((Spec (CommRingCat.of R)).formalCompletion
      (IdealSheafData.ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom)))} (f : M ⟶ N) :
    ((specSectionsTower J).map f) ≫ (specSectionsTowerIsoCompletion J fg N).hom =
      (specSectionsTowerIsoCompletion J fg M).hom ≫
        Functor.whiskerRight
          ((CoherentFormalModule.sectionsTower (AdicRing.completion J fg).ideal).map
            ((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).map f))
          (ModuleCat.restrictScalars (algebraMap R (AdicCompletion J R))) := by
  ext ⟨n⟩ : 2
  dsimp only [NatTrans.comp_app, specSectionsTowerIsoCompletion, asIso_hom,
    Functor.whiskerRight_app]
  rw [NatTrans.ofOpSequence_app, NatTrans.ofOpSequence_app, specSectionsTower_map,
    CoherentFormalModule.sectionsTower_map_app]
  exact specSectionsTowerCompletionLevelHom_naturality J fg f n

/-- The global-sections tower `specSectionsTower J` is naturally isomorphic to the global-sections
tower over `AdicCompletion J R` along `(specIsoSpfCompletion J fg).inv`, after restricting scalars
to `R` at every level. -/
def specSectionsTowerNatIsoCompletion (J : Ideal R) (fg : J.FG) :
    specSectionsTower J ≅
      CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv ⋙
        CoherentFormalModule.sectionsTower (AdicRing.completion J fg).ideal ⋙
          (Functor.whiskeringRight ℕᵒᵖ _ _).obj
            (ModuleCat.restrictScalars (algebraMap R (AdicCompletion J R))) :=
  NatIso.ofComponents (specSectionsTowerIsoCompletion J fg)
    (specSectionsTowerIsoCompletion_naturality J fg)

/-- At level `n`, `specSectionsTowerNatIsoCompletion J fg` pulls a global section back along
`(Spf.completionIso J fg).hom.app n` and applies the pullback coherence isomorphism. -/
theorem specSectionsTowerNatIsoCompletion_hom_app_app (J : Ideal R) (fg : J.FG)
    (M : CoherentFormalModule ((Spec (CommRingCat.of R)).formalCompletion
      (IdealSheafData.ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom))))
    (n : ℕ) (m : ((specSectionsTower J).obj M).obj (op n)) :
    ((specSectionsTowerNatIsoCompletion J fg).hom.app M).app (op n) m =
      moduleSpecΓFunctor.map
        (((CoherentFormalModule.pullbackComp (Spf.completionIso J fg).hom
            (specIso J).inv).hom.app M).app n ≫
          ((CoherentFormalModule.pullbackCongr
            (specIsoSpfCompletion_inv J fg).symm).hom.app M).app n)
        (moduleSpecΓFunctor.map
          ((Scheme.Modules.pullbackPushforwardAdjunction
            ((Spf.completionIso J fg).hom.app n)).unit.app
            (((CoherentFormalModule.pullback (specIso J).inv).obj M).obj n))
          m) :=
  specSectionsTowerCompletionLevelHom_apply J fg M n m

/-- Under `coherentFormalModuleEquivSpecOfFG J fg`, the underlying `R`-module of the finite
`AdicCompletion J R`-module corresponding to a coherent formal module `M` on `(Spec R)/V(J)` is
naturally isomorphic to the inverse limit `specSectionsLim J` of global sections on
`(Spec R)/V(J)`. -/
def coherentFormalModuleEquivSpecOfFGInverseCompRestrictScalarsIso (J : Ideal R) (fg : J.FG)
    [IsNoetherianRing (R ⧸ J)] :
    (coherentFormalModuleEquivSpecOfFG J fg).inverse ⋙
        (ModuleCat.isFG (AdicCompletion J R)).ι ⋙
          ModuleCat.restrictScalars (algebraMap R (AdicCompletion J R)) ≅
      specSectionsLim J :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft
      (CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv ⋙
        CoherentFormalModule.sectionsTower (AdicRing.completion J fg).ideal)
      (TauCeti.ModuleTower.limRestrictScalarsNatIso.{u} (algebraMap R (AdicCompletion J R))) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (specSectionsTowerNatIsoCompletion J fg).symm
      (TauCeti.ModuleTower.limFunctor R)

/-- On level-`n` projections, the inverse of
`coherentFormalModuleEquivSpecOfFGInverseCompRestrictScalarsIso J fg` pulls a global section back
along `(Spf.completionIso J fg).hom.app n` and applies the pullback coherence isomorphism. -/
theorem coherentFormalModuleEquivSpecOfFGInverseCompRestrictScalarsIso_inv_app_limπ
    (J : Ideal R) (fg : J.FG) [IsNoetherianRing (R ⧸ J)]
    (M : CoherentFormalModule ((Spec (CommRingCat.of R)).formalCompletion
      (IdealSheafData.ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom))))
    (n : ℕ) (y : ((specSectionsTower J).obj M).lim) :
    ((CoherentFormalModule.sectionsTower (AdicRing.completion J fg).ideal).obj
        ((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).obj M)).limπ n
      ((coherentFormalModuleEquivSpecOfFGInverseCompRestrictScalarsIso J fg).inv.app M y) =
      moduleSpecΓFunctor.map
        (((CoherentFormalModule.pullbackComp (Spf.completionIso J fg).hom
            (specIso J).inv).hom.app M).app n ≫
          ((CoherentFormalModule.pullbackCongr
            (specIsoSpfCompletion_inv J fg).symm).hom.app M).app n)
        (moduleSpecΓFunctor.map
          ((Scheme.Modules.pullbackPushforwardAdjunction
            ((Spf.completionIso J fg).hom.app n)).unit.app
            (((CoherentFormalModule.pullback (specIso J).inv).obj M).obj n))
          (((specSectionsTower J).obj M).limπ n y)) := by
  refine Eq.trans ?_
    (specSectionsTowerCompletionLevelHom_apply J fg M n (((specSectionsTower J).obj M).limπ n y))
  have happ : (coherentFormalModuleEquivSpecOfFGInverseCompRestrictScalarsIso J fg).inv.app M y =
      ((TauCeti.ModuleTower.limRestrictScalarsNatIso.{u} (algebraMap R (AdicCompletion J R))).app
          ((CoherentFormalModule.sectionsTower (AdicRing.completion J fg).ideal).obj
            ((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).obj M))).inv
        ((TauCeti.ModuleTower.limFunctor R).map (specSectionsTowerIsoCompletion J fg M).hom y) :=
    rfl
  rw [TauCeti.ModuleTower.limRestrictScalarsNatIso_app] at happ
  rw [happ]
  refine (TauCeti.ModuleTower.limπ_limRestrictScalarsIso_inv
    (algebraMap R (AdicCompletion J R))
    ((CoherentFormalModule.sectionsTower (AdicRing.completion J fg).ideal).obj
      ((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).obj M)) n _).trans ?_
  rw [TauCeti.ModuleTower.limFunctor_map]
  exact LinearMap.congr_fun
    (TauCeti.ModuleTower.limπ_comp_limMap (specSectionsTowerIsoCompletion J fg M).hom n) y

private lemma pullbackCompletionIso_comp_eq (J : Ideal R) (fg : J.FG)
    (M : CoherentFormalModule ((Spec (CommRingCat.of R)).formalCompletion
      (IdealSheafData.ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom))))
    (h_eq : (Spf.completionIso J fg).inv ≫ (specIsoSpfCompletion J fg).inv = (specIso J).inv) :
    (CoherentFormalModule.pullback (Spf.completionIso J fg).inv).map
        ((pullbackCompletionIso J fg).hom.app M) ≫
      (CoherentFormalModule.pullbackComp (Spf.completionIso J fg).inv
        (specIsoSpfCompletion J fg).inv).hom.app M ≫
        (CoherentFormalModule.pullbackCongr h_eq).hom.app M =
    (CoherentFormalModule.pullbackComp (Spf.completionIso J fg).inv
        (Spf.completionIso J fg).hom).hom.app
        ((CoherentFormalModule.pullback (specIso J).inv).obj M) ≫
      (CoherentFormalModule.pullbackCongr (Spf.completionIso J fg).inv_hom_id).hom.app
        ((CoherentFormalModule.pullback (specIso J).inv).obj M) ≫
        (CoherentFormalModule.pullbackId _).hom.app
          ((CoherentFormalModule.pullback (specIso J).inv).obj M) :=
  CoherentFormalModule.pullback_inv_map_pullbackComp_hom_comp_pullbackComp_hom_app
    (Spf.completionIso J fg) (specIso J).inv (specIsoSpfCompletion J fg).inv
    (specIsoSpfCompletion_inv J fg) h_eq M

private lemma pullbackCompletionIso_comp_eq_app (J : Ideal R) (fg : J.FG)
    (M : CoherentFormalModule ((Spec (CommRingCat.of R)).formalCompletion
      (IdealSheafData.ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom))))
    (n : ℕ)
    (h_eq : (Spf.completionIso J fg).inv ≫ (specIsoSpfCompletion J fg).inv = (specIso J).inv) :
    (Scheme.Modules.pullback ((Spf.completionIso J fg).inv.app n)).map
        (((pullbackCompletionIso J fg).hom.app M).app n) ≫
      ((CoherentFormalModule.pullbackComp (Spf.completionIso J fg).inv
        (specIsoSpfCompletion J fg).inv).hom.app M).app n ≫
        ((CoherentFormalModule.pullbackCongr h_eq).hom.app M).app n =
      (Scheme.Modules.pullbackCompIsoId
          (AdicThickeningSystem.inv_hom_id_app (Spf.completionIso J fg) n)).hom.app
        (((CoherentFormalModule.pullback (specIso J).inv).obj M).obj n) := by
  have hn := congrArg (·.app n) (pullbackCompletionIso_comp_eq J fg M h_eq)
  simp only [CoherentFormalModule.comp_app, CoherentFormalModule.pullback_map_app] at hn
  exact hn.trans
    (CoherentFormalModule.pullbackComp_hom_comp_pullbackCongr_hom_comp_pullbackId_hom_app_app
      (Spf.completionIso J fg).inv_hom_id _ n)

/-- On level-`n` projections,
`coherentFormalModuleEquivSpecOfFGInverseCompRestrictScalarsIso J fg` pulls a global section back
along `(Spf.completionIso J fg).inv.app n` and applies the pullback coherence isomorphism. -/
theorem coherentFormalModuleEquivSpecOfFGInverseCompRestrictScalarsIso_hom_app_limπ
    (J : Ideal R) (fg : J.FG) [IsNoetherianRing (R ⧸ J)]
    (M : CoherentFormalModule ((Spec (CommRingCat.of R)).formalCompletion
      (IdealSheafData.ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom))))
    (n : ℕ)
    (x : ((CoherentFormalModule.sectionsTower (AdicRing.completion J fg).ideal).obj
      ((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).obj M)).lim) :
    ((specSectionsTower J).obj M).limπ n
      ((coherentFormalModuleEquivSpecOfFGInverseCompRestrictScalarsIso J fg).hom.app M x) =
      moduleSpecΓFunctor.map
        (((CoherentFormalModule.pullbackComp (Spf.completionIso J fg).inv
            (specIsoSpfCompletion J fg).inv).hom.app M).app n ≫
          ((CoherentFormalModule.pullbackCongr
            (completionIso_inv_comp_specIsoSpfCompletion_inv J fg)).hom.app M).app n)
        (moduleSpecΓFunctor.map
          ((Scheme.Modules.pullbackPushforwardAdjunction
            ((Spf.completionIso J fg).inv.app n)).unit.app
            (((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).obj M).obj n))
          (((CoherentFormalModule.sectionsTower (AdicRing.completion J fg).ideal).obj
            ((CoherentFormalModule.pullback
              (specIsoSpfCompletion J fg).inv).obj M)).limπ n x)) := by
  have hx : (coherentFormalModuleEquivSpecOfFGInverseCompRestrictScalarsIso J fg).inv.app M
      ((coherentFormalModuleEquivSpecOfFGInverseCompRestrictScalarsIso J fg).hom.app M x) = x :=
    ConcreteCategory.congr_hom
      (Iso.hom_inv_id_app (coherentFormalModuleEquivSpecOfFGInverseCompRestrictScalarsIso J fg) M)
      x
  have hπ := congrArg
    (((CoherentFormalModule.sectionsTower (AdicRing.completion J fg).ideal).obj
      ((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).obj M)).limπ n) hx
  have hπ' := coherentFormalModuleEquivSpecOfFGInverseCompRestrictScalarsIso_inv_app_limπ J fg M n
    ((coherentFormalModuleEquivSpecOfFGInverseCompRestrictScalarsIso J fg).hom.app M x)
  let y' : Γ(((CoherentFormalModule.pullback (specIso J).inv).obj M).obj n, ⊤) :=
    ((specSectionsTower J).obj M).limπ n
      ((coherentFormalModuleEquivSpecOfFGInverseCompRestrictScalarsIso J fg).hom.app M x)
  let x' : Γ(((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).obj M).obj n, ⊤) :=
    ((CoherentFormalModule.sectionsTower (AdicRing.completion J fg).ideal).obj
      ((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).obj M)).limπ n x
  have hhy : (((pullbackCompletionIso J fg).hom.app M).app n).app ⊤
      (((Spf.completionIso J fg).hom.app n).pullbackSections
        (((CoherentFormalModule.pullback (specIso J).inv).obj M).obj n) ⊤ y') = x' := by
    rw [Scheme.Hom.pullbackSections_apply ((Spf.completionIso J fg).hom.app n)
      (((CoherentFormalModule.pullback (specIso J).inv).obj M).obj n) ⊤ y']
    exact hπ'.symm.trans hπ
  have hcancel := Scheme.Hom.pullbackSections_inv_hom_cancel
    (AdicThickeningSystem.inv_hom_id_app (Spf.completionIso J fg) n)
    (((pullbackCompletionIso J fg).hom.app M).app n)
    (((CoherentFormalModule.pullbackComp (Spf.completionIso J fg).inv
        (specIsoSpfCompletion J fg).inv).hom.app M).app n ≫
      ((CoherentFormalModule.pullbackCongr
        (completionIso_inv_comp_specIsoSpfCompletion_inv J fg)).hom.app M).app n)
    (pullbackCompletionIso_comp_eq_app J fg M n
      (completionIso_inv_comp_specIsoSpfCompletion_inv J fg))
    hhy
  rw [Scheme.Hom.pullbackSections_apply ((Spf.completionIso J fg).inv.app n)
    (((CoherentFormalModule.pullback (specIsoSpfCompletion J fg).inv).obj M).obj n) ⊤ x']
    at hcancel
  exact hcancel

end

end AlgebraicGeometry.Scheme.formalCompletion
