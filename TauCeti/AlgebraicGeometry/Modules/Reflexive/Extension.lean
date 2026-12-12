/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.CoherentHartogs.Basic
public import TauCeti.AlgebraicGeometry.Modules.Reflexive.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Unit
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Restriction.Pushforward
import TauCeti.RingTheory.Depth.Bijectivity
import TauCeti.RingTheory.Depth.Dual
import TauCeti.RingTheory.Localization.Module

/-!
# Hartogs extension for coherent reflexive sheaves

On a locally Noetherian scheme `X`, coherent reflexive `𝒪_X`-modules extend across closed subsets
of depth at least two, giving an equivalence of categories with coherent reflexive modules on the
open complement (`reflexiveExtensionEquivOfTwoLeDepth`, `reflexiveExtensionEquivOfIsNormalScheme`;
Stacks, Proposition 31.13.12 (0EBJ)).

## References

* [Stacks Project, Proposition 31.13.12](https://stacks.math.columbia.edu/tag/0EBJ)
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {X : Scheme.{u}}

/-! ### Hartogs extension for coherent reflexive sheaves -/

section Hartogs

variable [IsLocallyNoetherian X] (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
  [F.IsReflexive]

/-- Coherent reflexive Hartogs extension: `F ⟶ j_* (F|_Y)` is iso outside depth ≥ 2. -/
theorem IsReflexive.isIso_restrictAdjunction_unit_app_of_two_le_depth {Y : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x))) :
    IsIso ((restrictAdjunction j).unit.app F) :=
  F.isIso_restrictAdjunction_unit_app_of_two_le_depth j fun x hx ↦
    IsReflexive.two_le_stalkDepth F x (h x hx)

/-- Coherent reflexive Hartogs extension on sections: `Γ(F, ⊤) → Γ(F, U)` is bijective. -/
theorem IsReflexive.presheaf_map_leTop_bijective_of_two_le_depth (U : X.Opens) (h : ∀ x ∉ U,
    2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x))) :
    Function.Bijective (F.presheaf.map U.leTop.op) :=
  F.presheaf_map_leTop_bijective_of_two_le_depth U fun x hx ↦
    IsReflexive.two_le_stalkDepth F x (h x hx)

/-- Normal-scheme variant of `IsReflexive.isIso_restrictAdjunction_unit_app_of_two_le_depth`. -/
theorem IsReflexive.isIso_restrictAdjunction_unit_app_of_two_le_coheight
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] {Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange, 2 ≤ Order.coheight x) :
    IsIso ((restrictAdjunction j).unit.app F) :=
  IsReflexive.isIso_restrictAdjunction_unit_app_of_two_le_depth F j fun x hx ↦
    IsNormalScheme.two_le_depth_stalk x (h x hx)

/-- Normal-scheme specialization of `IsReflexive.presheaf_map_leTop_bijective_of_two_le_depth`. -/
theorem IsReflexive.presheaf_map_leTop_bijective_of_two_le_coheight
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] (U : X.Opens)
    (h : ∀ x ∉ U, 2 ≤ Order.coheight x) : Function.Bijective (F.presheaf.map U.leTop.op) :=
  IsReflexive.presheaf_map_leTop_bijective_of_two_le_depth F U fun x hx ↦
    IsNormalScheme.two_le_depth_stalk x (h x hx)

end Hartogs

/-! ### Reflexivity of reflexive hulls across depth two -/

private theorem bijective_stalkₗ_of_isIso_restrictFunctor_map {U : X.Opens} {M N : X.Modules}
    (φ : M ⟶ N) (hφ : IsIso ((restrictFunctor U.ι).map φ)) {x : X} (hx : x ∈ U) :
    Function.Bijective (φ.stalkₗ x) := by
  have happ {W : X.Opens} (hWU : W ≤ U) : Function.Bijective (φ.app W) := by
    have hiso : IsIso (((restrictFunctor U.ι).map φ).app (U.ι ⁻¹ᵁ W)) :=
      Hom.isIso_iff_isIso_app.mp hφ (U.ι ⁻¹ᵁ W)
    have heq : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, U.opensRange_ι, inf_eq_right.mpr hWU]
    exact (ConcreteCategory.isIso_iff_bijective _).mp (heq ▸ hiso)
  refine ⟨fun m₁ m₂ hm ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨W₁, hx₁, m₁₀, rfl⟩ := M.presheaf.exists_germ_eq m₁
    obtain ⟨W₂, hx₂, m₂₀, rfl⟩ := M.presheaf.exists_germ_eq m₂
    let W := W₁ ⊓ W₂ ⊓ U; have hxW : x ∈ W := ⟨⟨hx₁, hx₂⟩, hx⟩
    let j₁ : W ⟶ W₁ := homOfLE (inf_le_left.trans inf_le_left)
    let j₂ : W ⟶ W₂ := homOfLE (inf_le_left.trans inf_le_right)
    rw [← M.presheaf.germ_res_apply j₁ x hxW m₁₀,
      ← M.presheaf.germ_res_apply j₂ x hxW m₂₀] at hm ⊢
    simp only [Hom.stalkₗ_germ] at hm
    obtain ⟨V, hxV, i₁, i₂, hi⟩ := TopCat.Presheaf.germ_eq _ _ _ _ _ _ hm
    have hres : φ.app V (M.presheaf.map i₁.op (M.presheaf.map j₁.op m₁₀)) =
        φ.app V (M.presheaf.map i₂.op (M.presheaf.map j₂.op m₂₀)) := by
      simpa only [φ.naturality_apply] using hi
    have heq := (happ (i₁.le.trans inf_le_right)).1 hres
    rw [← M.presheaf.germ_res_apply i₁ x hxV, ← M.presheaf.germ_res_apply i₂ x hxV, heq]
  · obtain ⟨W, hxW, n₀, rfl⟩ := N.presheaf.exists_germ_eq n
    obtain ⟨m₁, hm₁⟩ := (happ inf_le_right).2 (N.presheaf.map (homOfLE inf_le_left).op n₀)
    have hxWU : x ∈ W ⊓ U := ⟨hxW, hx⟩
    exact ⟨M.presheaf.germ (W ⊓ U) x hxWU m₁,
      by rw [Hom.stalkₗ_germ, hm₁, N.presheaf.germ_res_apply]⟩

private theorem isCoherent_reflexiveHull [IsLocallyNoetherian X] (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] :
    (reflexiveHull M).IsQuasicoherent ∧ (reflexiveHull M).IsFiniteType := by
  have := isQuasicoherent_unit X
  have := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation (𝟙_ X.Modules)
  have := isQuasicoherent_ihom_of_isLocallyNoetherian M (𝟙_ X.Modules)
  have := isFiniteType_ihom_of_isLocallyNoetherian M (𝟙_ X.Modules)
  exact ⟨inferInstance, inferInstance⟩

private theorem isReflexive_stalk_of_isReflexive_restrict [IsLocallyNoetherian X] {Y : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType]
    [(N.restrict j).IsReflexive] {x : X} (hx : x ∈ j.opensRange) :
    Module.IsReflexive (X.presheaf.stalk x) (N.presheaf.stalk x) := by
  have := (isIso_restrictFunctor_map_doubleDualMap_iff j N).mpr inferInstance
  have hiso : IsIso ((restrictFunctor j.opensRange.ι).map (doubleDualMap N)) :=
    (isIso_restrictFunctor_map_iff_opensRange j (doubleDualMap N)).mp inferInstance
  have := (isPseudoCoherent_of_isLocallyNoetherian N).isFinitePresentation
  have := isQuasicoherent_unit X
  have := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation (𝟙_ X.Modules)
  refine ⟨?_⟩
  rw [← doubleDualStalkLinearEquiv_comp_stalkₗ_doubleDualMap N x, LinearMap.coe_comp]
  exact (doubleDualStalkLinearEquiv N x).bijective.comp
    (bijective_stalkₗ_of_isIso_restrictFunctor_map (doubleDualMap N) hiso hx)

private theorem depth_and_not_mem_associatedPrimes_of_two_le_stalk [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (V : X.affineOpens) (y : V.val)
    (p : Ideal Γ(X, V)) [p.IsPrime] (hloc : let := X.presheaf.algebra_section_stalk y
      IsLocalization.AtPrime (X.presheaf.stalk y.val) p)
    (hm : let := X.presheaf.algebra_section_stalk y; let := (reflexiveHull M).moduleSectionStalk y
      let := (reflexiveHull M).isScalarTower_sectionStalk y
      IsLocalizedModule p.primeCompl ((reflexiveHull M).germₗ y))
    (hdep : 2 ≤ IsLocalRing.depth
      (ModuleCat.of (X.presheaf.stalk y.val) (X.presheaf.stalk y.val))) :
    2 ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p)
        (LocalizedModule p.primeCompl Γ(reflexiveHull M, V))) ∧
      p ∉ associatedPrimes Γ(X, V)
        (Module.Dual Γ(X, V) (Module.Dual Γ(X, V) Γ(reflexiveHull M, V))) := by
  let := X.presheaf.algebra_section_stalk y; let := (reflexiveHull M).moduleSectionStalk y
  let := (reflexiveHull M).isScalarTower_sectionStalk y; obtain ⟨_, _⟩ := isCoherent_reflexiveHull M
  have := IsLocallyNoetherian.component_noetherian V
  have := (reflexiveHull M).finite_sections_of_isAffineOpen V V.property
  refine ⟨?_, (Ideal.FG.one_le_depth_localizedModule_iff (IsNoetherian.noetherian p)).mp ?_⟩
  · rw [← IsLocalRing.depth_eq_of_isLocalizedModule p (X.presheaf.stalk y.val)
      ((reflexiveHull M).germₗ y), ← stalkDepth_def]
    have := isQuasicoherent_unit X
    have := isQuasicoherent_ihom_of_isLocallyNoetherian M (𝟙_ X.Modules)
    have := isFiniteType_ihom_of_isLocallyNoetherian M (𝟙_ X.Modules)
    exact le_stalkDepth_dual ((ihom M).obj (𝟙_ X.Modules)) y.val le_rfl hdep
  · exact Ideal.le_depth_localizedModule_dual p (by decide : (1 : ℕ) ≤ 2) <|
      le_trans (by decide : (1 : ℕ∞) ≤ 2) (by
        rw [(IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
          (X.presheaf.stalk y.val)).toRingEquiv.depth_self_eq]; exact hdep)

/-- If `M` is coherent on locally Noetherian `X`, `M|_Y` is reflexive on open `j : Y ⟶ X`, and
points outside `j` have depth ≥ 2, then `reflexiveHull M` is reflexive. -/
theorem isReflexive_reflexiveHull_of_two_le_depth [IsLocallyNoetherian X] {Y : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    [(M.restrict j).IsReflexive] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x))) :
    (reflexiveHull M).IsReflexive := by
  obtain ⟨_, _⟩ := isCoherent_reflexiveHull M
  have := (isIso_restrictFunctor_map_doubleDualMap_iff j M).mpr inferInstance
  have : ((reflexiveHull M).restrict j).IsReflexive :=
    IsReflexive.of_iso (asIso ((restrictFunctor j).map (doubleDualMap M)))
  rw [isReflexive_iff_forall_affineOpens_sections]; intro V
  have := IsLocallyNoetherian.component_noetherian V
  have := (reflexiveHull M).finite_sections_of_isAffineOpen V V.property
  have := Module.finitePresentation_of_finite Γ(X, V) Γ(reflexiveHull M, V)
  have := Module.finitePresentation_of_finite Γ(X, V)
    (Module.Dual Γ(X, V) Γ(reflexiveHull M, V))
  refine ⟨LinearMap.bijective_of_depth_of_addCommGroup
    (Module.Dual.eval Γ(X, V) Γ(reflexiveHull M, V)) fun p _ ↦ ?_⟩
  let y : V.val := ⟨V.property.fromSpec ⟨p, inferInstance⟩,
    V.property.range_fromSpec.le ⟨⟨p, inferInstance⟩, rfl⟩⟩
  have hp' : V.property.primeIdealOf y = ⟨p, inferInstance⟩ := PrimeSpectrum.ext <| congrArg
    PrimeSpectrum.asIdeal (V.property.isOpenImmersion_fromSpec.base_open.injective
      (V.property.fromSpec_primeIdealOf y))
  let := X.presheaf.algebra_section_stalk y; let := (reflexiveHull M).moduleSectionStalk y
  let := (reflexiveHull M).isScalarTower_sectionStalk y
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk y.val) p := Eq.mp (congrArg
    (fun I : PrimeSpectrum Γ(X, V) ↦ IsLocalization.AtPrime (X.presheaf.stalk y.val) I.asIdeal) hp')
    (V.property.isLocalization_stalk y)
  have hm : IsLocalizedModule p.primeCompl ((reflexiveHull M).germₗ y) := Eq.mp (congrArg
    (fun I : PrimeSpectrum Γ(X, V) ↦ IsLocalizedModule I.asIdeal.primeCompl
      ((reflexiveHull M).germₗ y)) hp') ((reflexiveHull M).isLocalizedModule_germₗ y V.property)
  by_cases hy : y.val ∈ j.opensRange
  · have := isReflexive_stalk_of_isReflexive_restrict j (reflexiveHull M) hy
    exact Or.inl ((LocalizedModule.bijective_map_dual_eval_iff p.primeCompl
      (X.presheaf.stalk y.val) ((reflexiveHull M).germₗ y)).mpr (Module.bijective_dual_eval _ _))
  · exact Or.inr (depth_and_not_mem_associatedPrimes_of_two_le_stalk M V y p hloc hm (h y.val hy))

/-! ### Pushforward of coherent reflexive sheaves -/

private noncomputable def pushforwardIsoRestrictInv {Y Z : Scheme.{u}} (e : Y ≅ Z) (F : Y.Modules) :
    (pushforward e.hom).obj F ≅ F.restrict e.inv :=
  (restrictFunctorInvCompHomIso e.symm).symm.app ((pushforward e.hom).obj F) ≪≫
    (restrictFunctor e.inv).mapIso (asIso ((restrictAdjunction e.hom).counit.app F))

private noncomputable def restrictPushforwardOpensIso (U V : X.Opens) (F : U.toScheme.Modules) :
    ((pushforward U.ι).obj F).restrict V.ι ≅
      (pushforward (X.homOfLE (inf_le_left : V ⊓ U ≤ V))).obj
        (F.restrict (X.homOfLE (inf_le_right : V ⊓ U ≤ U))) := by
  let W := V ⊓ U
  let iU := X.homOfLE (inf_le_right : W ≤ U); let iV := X.homOfLE (inf_le_left : W ≤ V)
  have : IsIso ((restrictFunctor V.ι).map
      ((pushforwardRestriction iU U.ι W.ι (X.homOfLE_ι inf_le_right)).app F)) :=
    isIso_restrictFunctor_map_pushforwardRestriction_app inf_le_right le_rfl F
  exact asIso ((restrictFunctor V.ι).map
      ((pushforwardRestriction iU U.ι W.ι (X.homOfLE_ι inf_le_right)).app F)) ≪≫
    (restrictFunctor V.ι).mapIso
      ((pushforwardCongr (X.homOfLE_ι inf_le_left).symm).app (F.restrict iU) ≪≫
        ((pushforwardComp iV V.ι).symm.app (F.restrict iU))) ≪≫
    asIso ((restrictAdjunction V.ι).counit.app ((pushforward iV).obj (F.restrict iU)))

private theorem exists_coherent_reflexive_restrict_pushforward_iso [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (F : Y.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] [F.IsReflexive] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))
    (V : X.affineOpens) :
    ∃ (H : V.val.toScheme.Modules) (_ : H.IsQuasicoherent) (_ : H.IsFiniteType)
      (_ : H.IsReflexive), Nonempty (((pushforward j).obj F).restrict V.val.ι ≅ H) := by
  let U := j.opensRange; let F' : U.toScheme.Modules := (pushforward j.isoOpensRange.hom).obj F
  have hF'iso := pushforwardIsoRestrictInv j.isoOpensRange F
  have := (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso hF'iso.symm
    inferInstance
  have := SheafOfModules.IsFiniteType.of_iso (R := U.toScheme.ringCatSheaf) hF'iso.symm
  have := IsReflexive.of_iso hF'iso.symm
  let W := V.val ⊓ U
  let k := X.homOfLE (inf_le_left : W ≤ V.val); let iU := X.homOfLE (inf_le_right : W ≤ U)
  have eRes : ((pushforward j).obj F).restrict V.val.ι ≅ (pushforward k).obj (F'.restrict iU) :=
    (restrictFunctor V.val.ι).mapIso ((pushforwardCongr j.isoOpensRange_hom_ι.symm).app F ≪≫
      ((pushforwardComp j.isoOpensRange.hom U.ι).symm.app F)) ≪≫
      restrictPushforwardOpensIso U V.val F'
  have := IsLocallyNoetherian.component_noetherian V
  have := noetherianSpace_of_isAffineOpen V.val V.property
  have : QuasiCompact k := ⟨fun U _ _ ↦
    k.isOpenEmbedding.isInducing.isCompact_iff.mpr (NoetherianSpace.isCompact _)⟩
  obtain ⟨G, _, _, ⟨eG⟩⟩ := exists_isFiniteType_restrict_iso k (F'.restrict iU)
  let H := reflexiveHull G
  have hdepth : ∀ v ∉ k.opensRange, 2 ≤ IsLocalRing.depth (ModuleCat.of
      (V.val.toScheme.presheaf.stalk v) (V.val.toScheme.presheaf.stalk v)) := fun v hv ↦ by
    rw [(asIso (V.val.ι.stalkMap v)).commRingCatIsoToRingEquiv.symm.depth_self_eq]
    exact h (V.val.ι v) fun hm ↦ hv (by rw [Scheme.opensRange_homOfLE]; exact ⟨v.property, hm⟩)
  obtain ⟨_, _⟩ := isCoherent_reflexiveHull G
  have := IsReflexive.of_iso eG.symm
  have := isReflexive_reflexiveHull_of_two_le_depth k G hdepth
  have := (isIso_restrictFunctor_map_doubleDualMap_iff k G).mpr inferInstance
  have := IsReflexive.isIso_restrictAdjunction_unit_app_of_two_le_depth H k hdepth
  exact ⟨H, inferInstance, inferInstance, inferInstance, ⟨eRes ≪≫
    ((asIso ((restrictAdjunction k).unit.app H) ≪≫ (pushforward k).mapIso
      ((asIso ((restrictFunctor k).map (doubleDualMap G))).symm ≪≫ eG)).symm)⟩⟩

section Pushforward

variable [IsLocallyNoetherian X] {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
  (F : Y.Modules) [F.IsQuasicoherent] [F.IsFiniteType] [F.IsReflexive]
  (h : ∀ x ∉ j.opensRange,
    2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))

include h in
/-- Pushforward of a coherent reflexive module across depth ≥ 2 is quasi-coherent (Stacks 0EBJ). -/
@[stacks 0EBJ]
theorem isQuasicoherent_pushforward_of_isReflexive_of_two_le_depth :
    ((pushforward j).obj F).IsQuasicoherent :=
  (isQuasicoherent_iff_forall_affineOpens _).mpr fun V ↦ by
    obtain ⟨H, _, _, _, ⟨e⟩⟩ := exists_coherent_reflexive_restrict_pushforward_iso j F h V
    exact (SheafOfModules.isQuasicoherent V.val.toScheme.ringCatSheaf).prop_of_iso e.symm
      inferInstance

include h in
/-- Pushforward of a coherent reflexive module across depth ≥ 2 is finite type (Stacks 0EBJ). -/
@[stacks 0EBJ]
theorem isFiniteType_pushforward_of_isReflexive_of_two_le_depth :
    ((pushforward j).obj F).IsFiniteType :=
  TauCeti.AlgebraicGeometry.isFiniteType_of_isFiniteType_restrict_affineOpens _ fun V ↦ by
    obtain ⟨H, _, _, _, ⟨e⟩⟩ := exists_coherent_reflexive_restrict_pushforward_iso j F h V
    exact SheafOfModules.IsFiniteType.of_iso (R := V.val.toScheme.ringCatSheaf) e.symm

include h in
/-- Pushforward of a coherent reflexive module across depth ≥ 2 is reflexive (Stacks 0EBJ). -/
@[stacks 0EBJ]
theorem isReflexive_pushforward_of_isReflexive_of_two_le_depth :
    ((pushforward j).obj F).IsReflexive :=
  (isReflexive_iff_forall_affineOpens _).mpr fun V ↦ by
    obtain ⟨H, _, _, _, ⟨e⟩⟩ := exists_coherent_reflexive_restrict_pushforward_iso j F h V
    exact IsReflexive.of_iso e.symm

end Pushforward

/-! ### Equivalence of categories -/

/-- The object property of coherent reflexive `𝒪_X`-modules. -/
@[expose]
def isCoherentReflexive (X : Scheme.{u}) : ObjectProperty X.Modules :=
  fun M ↦ M.IsQuasicoherent ∧ M.IsFiniteType ∧ M.IsReflexive

/-- Characterization of membership in `isCoherentReflexive`. -/
@[simp]
theorem mem_isCoherentReflexive_iff (M : X.Modules) :
    isCoherentReflexive X M ↔ M.IsQuasicoherent ∧ M.IsFiniteType ∧ M.IsReflexive := Iff.rfl

/-- Equivalence between coherent reflexive `𝒪_X`-modules and coherent reflexive `𝒪_Y`-modules
when every point outside `j : Y ⟶ X` has depth ≥ 2 (Stacks, Proposition 31.13.12 (0EBJ)). -/
@[stacks 0EBJ, expose]
def reflexiveExtensionEquivOfTwoLeDepth [IsLocallyNoetherian X] {Y : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x))) :
    (isCoherentReflexive X).FullSubcategory ≌ (isCoherentReflexive Y).FullSubcategory :=
  CategoryTheory.Equivalence.mk
    { obj := fun ⟨M, _, _, _⟩ ↦ ⟨M.restrict j, inferInstance, inferInstance, inferInstance⟩
      map f := ObjectProperty.homMk ((restrictFunctor j).map f.hom)
      map_id _ := (isCoherentReflexive Y).hom_ext (by simp)
      map_comp _ _ := (isCoherentReflexive Y).hom_ext (by simp) }
    { obj := fun ⟨K, _, _, _⟩ ↦ ⟨(pushforward j).obj K,
        isQuasicoherent_pushforward_of_isReflexive_of_two_le_depth j _ h,
        isFiniteType_pushforward_of_isReflexive_of_two_le_depth j _ h,
        isReflexive_pushforward_of_isReflexive_of_two_le_depth j _ h⟩
      map f := ObjectProperty.homMk ((pushforward j).map f.hom)
      map_id _ := (isCoherentReflexive X).hom_ext (by simp)
      map_comp _ _ := (isCoherentReflexive X).hom_ext (by simp) }
    (NatIso.ofComponents (fun ⟨M, _, _, _⟩ ↦
      have := IsReflexive.isIso_restrictAdjunction_unit_app_of_two_le_depth M j h
      (isCoherentReflexive X).isoMk (asIso ((restrictAdjunction j).unit.app M)))
      fun _ ↦ (isCoherentReflexive X).hom_ext (by simp [Functor.comp_obj, Functor.comp_map]))
    (NatIso.ofComponents (fun ⟨K, _⟩ ↦
      (isCoherentReflexive Y).isoMk (asIso ((restrictAdjunction j).counit.app K)))
      fun _ ↦ (isCoherentReflexive Y).hom_ext (by simp [Functor.comp_obj, Functor.comp_map]))

/-- Normal-scheme specialization of `reflexiveExtensionEquivOfTwoLeDepth` across codimension ≥ 2
(Stacks 0EBJ). -/
@[stacks 0EBJ, expose]
def reflexiveExtensionEquivOfIsNormalScheme [IsLocallyNoetherian X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] {Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange, 2 ≤ Order.coheight x) :
    (isCoherentReflexive X).FullSubcategory ≌ (isCoherentReflexive Y).FullSubcategory :=
  reflexiveExtensionEquivOfTwoLeDepth j fun x hx ↦ IsNormalScheme.two_le_depth_stalk x (h x hx)

end

end AlgebraicGeometry.Scheme.Modules
