/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.InternalHom.FinitePresentation
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Restriction
public import TauCeti.AlgebraicGeometry.Modules.Reflexive.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Scheme.Depth
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.CategoryTheory.Monoidal.Closed.Basic
import TauCeti.CategoryTheory.Monoidal.Closed.Equivalence
import TauCeti.RingTheory.Depth.Bijectivity
import TauCeti.RingTheory.IntegralClosure.Reflexive
import TauCeti.RingTheory.Localization.Module

/-!
# Locality, stalks, depth, and reflexive hulls of reflexive sheaves

Reflexivity of an `𝒪_X`-module is Zariski-local (`isReflexive_iff_of_iSup_eq_top`,
`isReflexive_iff_forall_affineOpens`) and on a locally Noetherian scheme `X` is detected on stalks
(`isReflexive_iff_forall_stalk`; Stacks, Lemma 31.13.5 (0AY3)) and affine sections
(`isReflexive_iff_forall_affineOpens_sections`; Stacks, Lemma 31.13.2 (0AY0)). Coherent reflexive
modules have stalk depth at least two where `𝒪_{X,x}` does (`IsReflexive.two_le_stalkDepth`;
Stacks, Lemma 31.13.11 (0EBI)). On normal locally Noetherian schemes duals are reflexive
(`isReflexive_dual_of_isNormalScheme`; Stacks, Lemma 31.13.8 (0AY4)), and `reflexiveHull F` is the
left-adjoint reflexive hull (`reflexiveHullLift_unique`; Stacks, Remark 31.13.9 (0EBH)).

## References

* [Stacks Project, Lemma 31.13.2](https://stacks.math.columbia.edu/tag/0AY0)
* [Stacks Project, Lemma 31.13.5](https://stacks.math.columbia.edu/tag/0AY3)
* [Stacks Project, Lemma 31.13.8](https://stacks.math.columbia.edu/tag/0AY4)
* [Stacks Project, Remark 31.13.9](https://stacks.math.columbia.edu/tag/0EBH)
* [Stacks Project, Lemma 31.13.11](https://stacks.math.columbia.edu/tag/0EBI)
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {X : Scheme.{u}}

/-! ### Restriction and Zariski locality -/

private def pullbackEquivOfIso {Y Z : Scheme.{u}} (e : Y ≅ Z) : Z.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (pullback e.hom) (pullback e.inv)
    (pullbackCompIsoId e.inv_hom_id).symm (pullbackCompIsoId e.hom_inv_id)

/-- Pullback along any open immersion commutes with internal Hom of arbitrary module sheaves. -/
instance isIso_pullback_ihomComparison_app_of_isOpenImmersion {Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (M N : X.Modules) :
    IsIso (((pullback j).ihomComparison M).app N) := by
  have := Scheme.Opens.isIso_pullback_ihomComparison_app j.opensRange M N
  have : (pullback j.isoOpensRange.hom).IsEquivalence :=
    (pullbackEquivOfIso j.isoOpensRange).isEquivalence_functor
  have : IsIso (((pullback j.isoOpensRange.hom).ihomComparison
      ((pullback j.opensRange.ι).obj M)).app ((pullback j.opensRange.ι).obj N)) :=
    (NatTrans.isIso_iff_isIso_app _).mp
      ((pullback j.isoOpensRange.hom).ihomComparison_isIso_of_equivalence _) _
  have hcomp : IsIso (((pullback (j.isoOpensRange.hom ≫ j.opensRange.ι)).ihomComparison M).app N) :=
    (Scheme.Hom.isIso_pullback_ihomComparison_app_comp_iff j.isoOpensRange.hom
      j.opensRange.ι M N).mpr (Functor.map_isIso _ _)
  exact Scheme.Hom.isoOpensRange_hom_ι j ▸ hcomp

/-- Restricting the double-dual map of `M` along an open immersion `j` is an isomorphism if and
only if `M.restrict j` is reflexive. -/
theorem isIso_restrictFunctor_map_doubleDualMap_iff {Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (M : X.Modules) :
    IsIso ((restrictFunctor j).map (doubleDualMap M)) ↔ (M.restrict j).IsReflexive := by
  let P := pullback j; let e := restrictFunctorIsoPullback j
  have : IsIso ((P.ihomComparison M).app (𝟙_ X.Modules) ≫
      (ihom (P.obj M)).map (Functor.OplaxMonoidal.η P)) :=
    IsIso.comp_isIso
  have : IsIso ((P.ihomComparison ((ihom M).obj (𝟙_ X.Modules))).app (𝟙_ X.Modules) ≫
      (ihom (P.obj ((ihom M).obj (𝟙_ X.Modules)))).map (Functor.OplaxMonoidal.η P)) :=
    IsIso.comp_isIso
  have : IsIso ((pre ((P.ihomComparison M).app (𝟙_ X.Modules) ≫
      (ihom (P.obj M)).map (Functor.OplaxMonoidal.η P))).app (𝟙_ Y.Modules)) :=
    (NatTrans.isIso_iff_isIso_app _).mp inferInstance (𝟙_ Y.Modules)
  have hP : IsIso (P.map (doubleDualMap M)) ↔ IsIso (doubleDualMap (P.obj M)) := by
    rw [← isIso_comp_right_iff (P.map (doubleDualMap M))
      ((P.ihomComparison ((ihom M).obj (𝟙_ X.Modules))).app (𝟙_ X.Modules) ≫
        (ihom (P.obj ((ihom M).obj (𝟙_ X.Modules)))).map (Functor.OplaxMonoidal.η P)),
      P.map_doubleDualMap_comp_ihomComparison_app M, isIso_comp_right_iff]
  have hR : IsIso ((restrictFunctor j).map (doubleDualMap M)) ↔ IsIso (P.map (doubleDualMap M)) :=
    ⟨fun _ ↦ (NatIso.isIso_map_iff e (doubleDualMap M)).mp inferInstance,
      fun _ ↦ (NatIso.isIso_map_iff e (doubleDualMap M)).mpr inferInstance⟩
  have hIso : (M.restrict j).IsReflexive ↔ IsIso (doubleDualMap (P.obj M)) :=
    ⟨fun _ ↦ (IsReflexive.of_iso (e.app M)).isIso_doubleDualMap,
      fun h ↦ @IsReflexive.of_iso _ _ _ (e.app M).symm ⟨h⟩⟩
  exact hR.trans (hP.trans hIso.symm)

/-- The restriction of a reflexive `𝒪_X`-module along an open immersion is reflexive. -/
instance IsReflexive.restrict {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules)
    [M.IsReflexive] : (M.restrict j).IsReflexive :=
  (isIso_restrictFunctor_map_doubleDualMap_iff j M).mp inferInstance

/-- Reflexivity of an `𝒪_X`-module is local on any open cover. -/
theorem isReflexive_iff_of_iSup_eq_top {ι : Sort*} (M : X.Modules) (U : ι → X.Opens)
    (hU : ⨆ i, U i = ⊤) : M.IsReflexive ↔ ∀ i, (M.restrict (U i).ι).IsReflexive := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ⟨?_⟩⟩
  let B : {V : X.Opens // ∃ i, V ≤ U i} → X.Opens := fun V ↦ V.val
  have hB : TopologicalSpace.Opens.IsBasis (Set.range B) := by
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro W x hx
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hU.symm ▸ trivial : x ∈ ⨆ i, U i)
    exact ⟨W ⊓ U i, ⟨⟨W ⊓ U i, i, inf_le_right⟩, rfl⟩, ⟨hx, hi⟩, inf_le_left⟩
  refine Hom.isIso_of_isBasis (doubleDualMap M) hB fun ⟨V, i, hi⟩ ↦ ?_
  have : IsIso ((restrictFunctor (U i).ι).map (doubleDualMap M)) :=
    (isIso_restrictFunctor_map_doubleDualMap_iff (U i).ι M).mpr (h i)
  have htop : IsIso (((restrictFunctor V.ι).map (doubleDualMap M)).app ⊤) :=
    Hom.isIso_iff_isIso_app.mp (isIso_restrictFunctor_map_of_le (doubleDualMap M) hi) ⊤
  have himg : V.ι ''ᵁ (⊤ : V.toScheme.Opens) = V := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
  dsimp only [B]; rw [← himg]; exact htop

/-- An `𝒪_X`-module is reflexive if and only if its restriction to every affine open is
reflexive. -/
theorem isReflexive_iff_forall_affineOpens (M : X.Modules) :
    M.IsReflexive ↔ ∀ U : X.affineOpens, (M.restrict U.val.ι).IsReflexive :=
  isReflexive_iff_of_iSup_eq_top M (fun U : X.affineOpens ↦ U.val) (iSup_affineOpens_eq_top X)

/-! ### Stalk and affine characterizations -/

/-- For a module `M` such that `M` and `M^∨` are finitely presented, the stalk of the double dual
`M^∨∨` at `x` is canonically linearly equivalent to
`Module.Dual 𝒪_{X,x} (Module.Dual 𝒪_{X,x} M_x)`. -/
def doubleDualStalkLinearEquiv (M : X.Modules) [M.IsFinitePresentation]
    [((ihom M).obj (𝟙_ X.Modules)).IsFinitePresentation] (x : X) :
    ((ihom ((ihom M).obj (𝟙_ X.Modules))).obj (𝟙_ X.Modules)).presheaf.stalk x ≃ₗ[
        X.presheaf.stalk x]
      Module.Dual (X.presheaf.stalk x) (Module.Dual (X.presheaf.stalk x) (M.presheaf.stalk x)) :=
  (dualStalkLinearEquiv ((ihom M).obj (𝟙_ X.Modules)) x).trans
    (LinearEquiv.congrLeft (X.presheaf.stalk x) (X.presheaf.stalk x)
      (dualStalkLinearEquiv M x))

private theorem ihomObjEquiv_doubleDualMap_apply (M : X.Modules) (W : X.Opens)
    (m₁ : Γ(M, W)) (φ₁ : Γ((ihom M).obj (𝟙_ X.Modules), W)) :
    ((((ihom M).obj (𝟙_ X.Modules)).ihomObjEquiv (𝟙_ X.Modules) W
      ((doubleDualMap M).app W m₁)).val.app (op (Over.mk (𝟙 W)))) φ₁ =
      ((M.ihomObjEquiv (𝟙_ X.Modules) W φ₁).val.app (op (Over.mk (𝟙 W)))) m₁ := by
  let M' : _root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := M
  let D' := (ihom M').obj (𝟙_ _)
  let F := _root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)
  let : F.LaxBraided := TauCeti.SheafOfModules.forgetLaxBraided X.sheaf
  let μ := Functor.LaxMonoidal.μ F
  have h1 := (SheafOfModules.ihom_ev_app_tmul (R := X.sheaf) D' (𝟙_ _) W φ₁
    ((doubleDualMap M').val.app (op W) m₁)).symm
  have h2 := (SheafOfModules.ihom_ev_app_tmul (R := X.sheaf) M' (𝟙_ _) W m₁ φ₁).symm
  have hw := congrArg (fun α : D' ⊗ M' ⟶ 𝟙_ _ ↦ α.val.app (op W))
    (whiskerLeft_doubleDualMap_comp_ev M')
  have hμw := congrArg (fun k ↦ k.app (op W))
    (Functor.LaxMonoidal.μ_natural_right F D' (doubleDualMap M'))
  have hμb := congrArg (fun k ↦ k.app (op W)) (Functor.LaxBraided.braided (F := F) D' M')
  simp only [PresheafOfModules.comp_app] at hμw hμb
  let m₁' : ↑(M'.val.obj (op W)) := m₁; let φ₁' : ↑(D'.val.obj (op W)) := φ₁
  have hwl : (D'.val ◁ (doubleDualMap M').val).app (op W)
      (φ₁' ⊗ₜ[X.sheaf.obj.obj (op W)] m₁') =
      φ₁' ⊗ₜ[X.sheaf.obj.obj (op W)] ((doubleDualMap M').val.app (op W) m₁') :=
    ModuleCat.MonoidalCategory.whiskerLeft_apply (R := X.sheaf.obj.obj (op W))
      (D'.val.obj (op W)) ((doubleDualMap M').val.app (op W)) φ₁' m₁'
  have hbr : ((β_ (F.obj D') (F.obj M')).hom.app (op W))
      (φ₁' ⊗ₜ[X.sheaf.obj.obj (op W)] m₁') = m₁' ⊗ₜ[X.sheaf.obj.obj (op W)] φ₁' := by
    erw [ModuleCat.MonoidalCategory.braiding_hom_apply]; simp; rfl
  have hL := (congrArg (((ihom.ev D').app (𝟙_ _)).val.app (op W) ∘
      (μ D' ((ihom D').obj (𝟙_ _))).app (op W)) hwl.symm).trans
    (congrArg (((ihom.ev D').app (𝟙_ _)).val.app (op W))
      (congrArg (fun k ↦ k (φ₁' ⊗ₜ[X.sheaf.obj.obj (op W)] m₁')) hμw))
  have hR := (congrArg (((ihom.ev M').app (𝟙_ _)).val.app (op W) ∘
      (μ M' D').app (op W)) hbr.symm).trans
    (congrArg (((ihom.ev M').app (𝟙_ _)).val.app (op W))
      (congrArg (fun k ↦ k (φ₁' ⊗ₜ[X.sheaf.obj.obj (op W)] m₁')) hμb).symm)
  exact h1.trans (hL.trans ((congrArg (fun k ↦
    k ((μ D' M').app (op W) (φ₁' ⊗ₜ[X.sheaf.obj.obj (op W)] m₁'))) hw).trans
    (hR.symm.trans h2.symm)))

/-- Under `doubleDualStalkLinearEquiv`, the stalk map of `doubleDualMap M` at `x` corresponds
to the algebraic evaluation map `Module.Dual.eval 𝒪_{X,x} M_x`. -/
theorem doubleDualStalkLinearEquiv_comp_stalkₗ_doubleDualMap (M : X.Modules)
    [M.IsFinitePresentation] [((ihom M).obj (𝟙_ X.Modules)).IsFinitePresentation] (x : X) :
    (doubleDualStalkLinearEquiv M x).toLinearMap ∘ₗ (doubleDualMap M).stalkₗ x =
      Module.Dual.eval (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  ext m φ
  obtain ⟨U, hxU, m₀, rfl⟩ := M.presheaf.exists_germ_eq m
  obtain ⟨φ, rfl⟩ := (dualStalkLinearEquiv M x).surjective φ
  obtain ⟨V, hxV, φ₀, rfl⟩ := ((ihom M).obj (𝟙_ X.Modules)).presheaf.exists_germ_eq φ
  let W := U ⊓ V; have hxW : x ∈ W := ⟨hxU, hxV⟩
  let iU : W ⟶ U := homOfLE inf_le_left; let iV : W ⟶ V := homOfLE inf_le_right
  rw [← M.presheaf.germ_res_apply iU x hxW m₀,
    ← ((ihom M).obj (𝟙_ X.Modules)).presheaf.germ_res_apply iV x hxW φ₀]
  simp only [doubleDualStalkLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.congrLeft_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Hom.stalkₗ_germ, Module.Dual.eval_apply]
  -- Unfold `doubleDualStalkLinearEquiv` to `dualStalkLinearEquiv` on the dual and simplify germs.
  change (dualStalkLinearEquiv ((ihom M).obj (𝟙_ X.Modules)) x
    (((ihom ((ihom M).obj (𝟙_ X.Modules))).obj (𝟙_ X.Modules)).presheaf.germ W x hxW
      ((doubleDualMap M).app W (M.presheaf.map iU.op m₀))))
      ((dualStalkLinearEquiv M x).symm (dualStalkLinearEquiv M x
        (((ihom M).obj (𝟙_ X.Modules)).presheaf.germ W x hxW
          (((ihom M).obj (𝟙_ X.Modules)).presheaf.map iV.op φ₀)))) = _
  rw [LinearEquiv.symm_apply_apply, dualStalkLinearEquiv_germ_apply,
    dualStalkLinearEquiv_germ_apply, ihomObjEquiv_doubleDualMap_apply]

private theorem isIso_iff_isIso_mapPresheaf {M N : X.Modules} (φ : M ⟶ N) :
    IsIso φ ↔ IsIso φ.mapPresheaf := by
  rw [Hom.isIso_iff_isIso_app, NatTrans.isIso_iff_isIso_app]
  refine ⟨fun h U ↦ ?_, fun h U ↦ ?_⟩
  · rw [mapPresheaf_app]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ((ConcreteCategory.isIso_iff_bijective _).mp (h U.unop))
  · have happ := h (op U); rw [mapPresheaf_app] at happ
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ((ConcreteCategory.isIso_iff_bijective _).mp happ)

/-- An `𝒪_X`-module `M` such that `M` and `M^∨` are finitely presented is reflexive if and only
if every stalk `M_x` is reflexive over `𝒪_{X,x}` (Stacks, Lemma 31.13.5 (0AY3)). -/
@[stacks 0AY3]
theorem isReflexive_iff_forall_stalk_of_isFinitePresentation (M : X.Modules)
    [M.IsFinitePresentation] [((ihom M).obj (𝟙_ X.Modules)).IsFinitePresentation] :
    M.IsReflexive ↔ ∀ x : X, Module.IsReflexive (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  refine ⟨fun ⟨h⟩ x ↦ ⟨?_⟩, fun h ↦ ⟨?_⟩⟩
  · have := (isIso_iff_isIso_mapPresheaf (doubleDualMap M)).mp h
    have hbij : Function.Bijective ((doubleDualMap M).stalkₗ x) := by
      rw [Hom.coe_stalkₗ]
      exact (ConcreteCategory.isIso_iff_bijective _).mp
        ((TopCat.Presheaf.stalkFunctor _ x).map_isIso _)
    rw [← doubleDualStalkLinearEquiv_comp_stalkₗ_doubleDualMap M x, LinearMap.coe_comp]
    exact (doubleDualStalkLinearEquiv M x).bijective.comp hbij
  · have hstalk (x : X) : Function.Bijective ((doubleDualMap M).stalkₗ x) := by
      have := h x
      have heq : ⇑((doubleDualMap M).stalkₗ x) = ⇑(doubleDualStalkLinearEquiv M x).symm ∘
          ⇑(Module.Dual.eval (X.presheaf.stalk x) (M.presheaf.stalk x)) := by
        rw [← doubleDualStalkLinearEquiv_comp_stalkₗ_doubleDualMap M x]
        ext z; exact (LinearEquiv.symm_apply_apply (doubleDualStalkLinearEquiv M x) _).symm
      rw [heq]
      exact (doubleDualStalkLinearEquiv M x).symm.bijective.comp (Module.bijective_dual_eval _ _)
    let ψ : (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} X) ⟶
        ⟨((ihom ((ihom M).obj (𝟙_ X.Modules))).obj (𝟙_ X.Modules)).presheaf,
          ((ihom ((ihom M).obj (𝟙_ X.Modules))).obj (𝟙_ X.Modules)).isSheaf⟩ :=
      ObjectProperty.homMk (doubleDualMap M).mapPresheaf
    have : IsIso ψ := (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso ψ).mpr fun x ↦
      (ConcreteCategory.isIso_iff_bijective _).mpr (by erw [← Hom.coe_stalkₗ]; exact hstalk x)
    exact (isIso_iff_isIso_mapPresheaf (doubleDualMap M)).mpr
      (Functor.map_isIso (TopCat.Sheaf.forget _ _) ψ)

/-- On a locally Noetherian scheme, a coherent `𝒪_X`-module is reflexive if and only if every
stalk `M_x` is reflexive over `𝒪_{X,x}` (Stacks, Lemma 31.13.5 (0AY3)). -/
@[stacks 0AY3]
theorem isReflexive_iff_forall_stalk [IsLocallyNoetherian X] (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] :
    M.IsReflexive ↔ ∀ x : X, Module.IsReflexive (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  have := (isPseudoCoherent_of_isLocallyNoetherian M).isFinitePresentation
  have := isQuasicoherent_unit X
  have : (𝟙_ X.Modules).IsFiniteType :=
    SheafOfModules.instIsFiniteTypeOfIsFinitePresentation (𝟙_ X.Modules)
  exact isReflexive_iff_forall_stalk_of_isFinitePresentation M

private theorem bijective_localized_dual_eval_of_stalk (M : X.Modules) [M.IsQuasicoherent]
    (U : X.affineOpens) [Module.FinitePresentation Γ(X, U) Γ(M, U)]
    [Module.FinitePresentation Γ(X, U) (Module.Dual Γ(X, U) Γ(M, U))]
    (p : Ideal Γ(X, U)) [p.IsPrime] :
    let y : U.val := ⟨U.property.fromSpec ⟨p, inferInstance⟩,
      U.property.range_fromSpec.le ⟨⟨p, inferInstance⟩, rfl⟩⟩
    Function.Bijective (LocalizedModule.map p.primeCompl (Module.Dual.eval Γ(X, U) Γ(M, U))) ↔
      Module.IsReflexive (X.presheaf.stalk y.val) (M.presheaf.stalk y.val) := by
  intro y
  have hp' : U.property.primeIdealOf y = ⟨p, inferInstance⟩ := PrimeSpectrum.ext
    (congrArg PrimeSpectrum.asIdeal (U.property.isOpenImmersion_fromSpec.base_open.injective
      (U.property.fromSpec_primeIdealOf y)))
  let := X.presheaf.algebra_section_stalk y; let := M.moduleSectionStalk y
  let := M.isScalarTower_sectionStalk y
  have : IsLocalization.AtPrime (X.presheaf.stalk y.val) p := Eq.mp (congrArg
    (fun I : PrimeSpectrum Γ(X, U) ↦ IsLocalization.AtPrime (X.presheaf.stalk y.val) I.asIdeal) hp')
    (U.property.isLocalization_stalk y)
  have : IsLocalizedModule p.primeCompl (M.germₗ y) := Eq.mp (congrArg
    (fun I : PrimeSpectrum Γ(X, U) ↦ IsLocalizedModule I.asIdeal.primeCompl (M.germₗ y)) hp')
    (M.isLocalizedModule_germₗ y U.property)
  exact (LocalizedModule.bijective_map_dual_eval_iff p.primeCompl
    (X.presheaf.stalk y.val) (M.germₗ y)).trans
    ⟨fun h ↦ ⟨h⟩, fun _ ↦ Module.bijective_dual_eval _ _⟩

/-- On a locally Noetherian scheme, a coherent `𝒪_X`-module `M` is reflexive if and only if
`Γ(M, U)` is a reflexive `Γ(X, U)`-module for affine opens `U` (Stacks 0AY0). -/
@[stacks 0AY0]
theorem isReflexive_iff_forall_affineOpens_sections [IsLocallyNoetherian X] (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] :
    M.IsReflexive ↔ ∀ U : X.affineOpens, Module.IsReflexive Γ(X, U) Γ(M, U) := by
  rw [isReflexive_iff_forall_stalk]
  have hfp (U : X.affineOpens) : IsNoetherianRing Γ(X, U) ∧
      Module.FinitePresentation Γ(X, U) Γ(M, U) ∧
      Module.FinitePresentation Γ(X, U) (Module.Dual Γ(X, U) Γ(M, U)) := by
    have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
    have : Module.Finite Γ(X, U) Γ(M, U) := M.finite_sections_of_isAffineOpen U U.property
    exact ⟨inferInstance, Module.finitePresentation_of_finite _ _,
      Module.finitePresentation_of_finite _ _⟩
  refine ⟨fun h U ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨_, _, _⟩ := hfp U
    exact ⟨LinearMap.bijective_of_depth (Module.Dual.eval Γ(X, U) Γ(M, U)) fun p _ ↦
      Or.inl ((bijective_localized_dual_eval_of_stalk M U p).mpr (h _))⟩
  · obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    let U' : X.affineOpens := ⟨U, hU⟩; obtain ⟨_, _, _⟩ := hfp U'; let x' : U := ⟨x, hxU⟩
    let := X.presheaf.algebra_section_stalk x'; let := M.moduleSectionStalk x'
    let := M.isScalarTower_sectionStalk x'; have := hU.isLocalization_stalk x'
    have := M.isLocalizedModule_germₗ x' hU
    exact ⟨(LocalizedModule.bijective_map_dual_eval_iff (hU.primeIdealOf x').asIdeal.primeCompl
      (X.presheaf.stalk x) (M.germₗ x')).mp
      ⟨LocalizedModule.map_injective _ _ (Module.bijective_dual_eval Γ(X, U') Γ(M, U')).1,
        LocalizedModule.map_surjective _ _ (Module.bijective_dual_eval Γ(X, U') Γ(M, U')).2⟩⟩

/-! ### Stalk depth of coherent reflexive sheaves -/

/-- A coherent reflexive `𝒪_X`-module on a locally Noetherian scheme has stalk depth at least two
at every point where `𝒪_{X,x}` has depth at least two (Stacks, Lemma 31.13.11 (0EBI)). -/
@[stacks 0EBI]
theorem IsReflexive.two_le_stalkDepth [IsLocallyNoetherian X] (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] [F.IsReflexive] (x : X) (hdepth : 2 ≤
      IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x))) :
    2 ≤ F.stalkDepth x := by
  have := isQuasicoherent_ihom_of_isLocallyNoetherian F (𝟙_ X.Modules)
  have := isFiniteType_ihom_of_isLocallyNoetherian F (𝟙_ X.Modules)
  rw [stalkDepth_congr (IsReflexive.doubleDualIso F) x]
  exact le_stalkDepth_dual ((ihom F).obj (𝟙_ X.Modules)) x le_rfl hdepth

/-- On a normal locally Noetherian scheme, every coherent reflexive `𝒪_X`-module has stalk depth
at least two at every point of coheight at least two. -/
theorem IsReflexive.two_le_stalkDepth_of_isNormalScheme [IsLocallyNoetherian X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] (F : X.Modules) [F.IsQuasicoherent]
    [F.IsFiniteType] [F.IsReflexive] (x : X) (hx : 2 ≤ Order.coheight x) : 2 ≤ F.stalkDepth x :=
  IsReflexive.two_le_stalkDepth F x (IsNormalScheme.two_le_depth_stalk x hx)

/-! ### Reflexive duals and reflexive hulls -/

/-- On a normal locally Noetherian scheme, `𝓗om(F, 𝒪_X)` is reflexive for coherent `F`
(Stacks 0AY4). -/
@[stacks 0AY4]
instance isReflexive_dual_of_isNormalScheme [IsLocallyNoetherian X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] : ((ihom F).obj (𝟙_ X.Modules)).IsReflexive := by
  have := isQuasicoherent_unit X
  have := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation (𝟙_ X.Modules)
  rw [isReflexive_iff_forall_stalk]; intro x
  have := (isPseudoCoherent_of_isLocallyNoetherian F).isFinitePresentation
  have := finite_stalk F x
  exact Module.equiv (dualStalkLinearEquiv F x).symm

/-- The **reflexive hull** `F^∨∨` of an `𝒪_X`-module `F`. -/
abbrev reflexiveHull (F : X.Modules) : X.Modules :=
  (ihom ((ihom F).obj (𝟙_ X.Modules))).obj (𝟙_ X.Modules)

/-- The canonical unit morphism `F ⟶ F^∨∨` into the reflexive hull, given by evaluation. -/
abbrev reflexiveHullUnit (F : X.Modules) : F ⟶ reflexiveHull F := doubleDualMap F

/-- Universal lift `F^∨∨ ⟶ G` of `f : F ⟶ G` into reflexive `G` (Stacks, Remark 31.13.9 (0EBH)). -/
@[stacks 0EBH]
def reflexiveHullLift {F G : X.Modules} [G.IsReflexive] (f : F ⟶ G) : reflexiveHull F ⟶ G :=
  (pre ((pre f).app (𝟙_ X.Modules))).app (𝟙_ X.Modules) ≫ (IsReflexive.doubleDualIso G).inv

/-- Precomposing the universal lift `F^∨∨ ⟶ G` with the unit `F ⟶ F^∨∨` recovers `f`. -/
@[reassoc (attr := simp)]
theorem reflexiveHullUnit_comp_reflexiveHullLift {F G : X.Modules} [G.IsReflexive] (f : F ⟶ G) :
    reflexiveHullUnit F ≫ reflexiveHullLift f = f := by
  rw [reflexiveHullLift, ← Category.assoc, ← doubleDualMap_naturality, Category.assoc,
    ← IsReflexive.doubleDualIso_hom G, Iso.hom_inv_id, Category.comp_id]

/-- Uniqueness of the universal lift out of the reflexive hull when `F^∨` is reflexive. -/
theorem reflexiveHullLift_unique {F G : X.Modules} [((ihom F).obj (𝟙_ X.Modules)).IsReflexive]
    [G.IsReflexive] (f : F ⟶ G) (g : reflexiveHull F ⟶ G) (hg : reflexiveHullUnit F ≫ g = f) :
    g = reflexiveHullLift f := by
  have hiso : IsIso ((pre (doubleDualMap F)).app (𝟙_ X.Modules)) := by
    have : IsIso (doubleDualMap ((ihom F).obj (𝟙_ X.Modules)) ≫
        (pre (doubleDualMap F)).app (𝟙_ X.Modules)) := by
      rw [doubleDualMap_comp_pre_doubleDualMap]; infer_instance
    exact IsIso.of_isIso_comp_left (doubleDualMap ((ihom F).obj (𝟙_ X.Modules))) _
  have hpre : (pre (doubleDualMap F ≫ g)).app (𝟙_ X.Modules) =
      (pre (doubleDualMap F ≫ reflexiveHullLift f)).app (𝟙_ X.Modules) := by
    rw [hg, reflexiveHullUnit_comp_reflexiveHullLift]
  simp only [pre_map, NatTrans.comp_app] at hpre
  have hdd := congrArg (fun k ↦ (pre k).app (𝟙_ X.Modules))
    ((cancel_mono ((pre (doubleDualMap F)).app (𝟙_ X.Modules))).mp hpre)
  have hnat := doubleDualMap_naturality g
  rw [hdd, ← doubleDualMap_naturality (reflexiveHullLift f)] at hnat
  exact (cancel_mono (doubleDualMap G)).mp hnat

/-- Lifting the unit `F ⟶ F^∨∨` gives the identity of `F^∨∨`. -/
@[simp]
theorem reflexiveHullLift_reflexiveHullUnit (F : X.Modules)
    [((ihom F).obj (𝟙_ X.Modules)).IsReflexive] :
    reflexiveHullLift (reflexiveHullUnit F) = 𝟙 (reflexiveHull F) :=
  (reflexiveHullLift_unique _ _ (Category.comp_id _)).symm

/-- The universal lift is compatible with postcomposition by a morphism of reflexive modules. -/
theorem reflexiveHullLift_comp {F G H : X.Modules} [((ihom F).obj (𝟙_ X.Modules)).IsReflexive]
    [G.IsReflexive] [H.IsReflexive] (f : F ⟶ G) (g : G ⟶ H) :
    reflexiveHullLift f ≫ g = reflexiveHullLift (f ≫ g) :=
  reflexiveHullLift_unique (f ≫ g) (reflexiveHullLift f ≫ g) (by simp)

end

end AlgebraicGeometry.Scheme.Modules
