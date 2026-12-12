/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.CoherentHartogs.Basic
public import TauCeti.AlgebraicGeometry.Modules.Reflexive.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Unit
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Restriction.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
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

/-- For coherent reflexive `F`, the unit `F ⟶ j_* (F|_Y)` is an isomorphism when `depth 𝒪_{X,x} ≥ 2`
for every `x` outside the image of `j`. -/
theorem IsReflexive.isIso_restrictAdjunction_unit_app_of_two_le_depth {Y : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x))) :
    IsIso ((restrictAdjunction j).unit.app F) :=
  F.isIso_restrictAdjunction_unit_app_of_two_le_depth j fun x hx ↦
    IsReflexive.two_le_stalkDepth F x (h x hx)

/-- For coherent reflexive `F`, restriction `Γ(F, ⊤) → Γ(F, U)` is bijective when
`depth 𝒪_{X,x} ≥ 2` for every `x ∉ U`. -/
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

private theorem isReflexive_stalk_of_isReflexive_restrict [IsLocallyNoetherian X] {Y : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType]
    [(N.restrict j).IsReflexive] {x : X} (hx : x ∈ j.opensRange) :
    Module.IsReflexive (X.presheaf.stalk x) (N.presheaf.stalk x) := by
  have := (isIso_restrictFunctor_map_doubleDualMap_iff j N).mpr inferInstance
  have := (isPseudoCoherent_of_isLocallyNoetherian N).isFinitePresentation
  refine ⟨?_⟩
  rw [← doubleDualStalkLinearEquiv_comp_stalkₗ_doubleDualMap N x, LinearMap.coe_comp]
  exact (doubleDualStalkLinearEquiv N x).bijective.comp
    ((doubleDualMap N).stalkₗ_bijective_of_isIso_restrictFunctor_map j hx)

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
  let := (reflexiveHull M).isScalarTower_sectionStalk y
  have := IsLocallyNoetherian.component_noetherian V
  have := (reflexiveHull M).finite_sections_of_isAffineOpen V V.property
  refine ⟨?_, (Ideal.FG.one_le_depth_localizedModule_iff (IsNoetherian.noetherian p)).mp ?_⟩
  · rw [← IsLocalRing.depth_eq_of_isLocalizedModule p (X.presheaf.stalk y.val)
      ((reflexiveHull M).germₗ y), ← stalkDepth_def]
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
  let := X.presheaf.algebra_section_stalk y; let := (reflexiveHull M).moduleSectionStalk y
  let := (reflexiveHull M).isScalarTower_sectionStalk y
  obtain ⟨hloc, hm⟩ := isLocalization_stalk_and_isLocalizedModule_germₗ_fromSpec
    V.property (reflexiveHull M) ⟨p, inferInstance⟩
  by_cases hy : y.val ∈ j.opensRange
  · have := isReflexive_stalk_of_isReflexive_restrict j (reflexiveHull M) hy
    exact Or.inl ((LocalizedModule.bijective_map_dual_eval_iff p.primeCompl
      (X.presheaf.stalk y.val) ((reflexiveHull M).germₗ y)).mpr (Module.bijective_dual_eval _ _))
  · exact Or.inr (depth_and_not_mem_associatedPrimes_of_two_le_stalk M V y p hloc hm (h y.val hy))

/-! ### Pushforward of coherent reflexive sheaves -/

private theorem exists_coherent_reflexive_restrict_pushforward_iso [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (F : Y.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] [F.IsReflexive] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))
    (V : X.affineOpens) :
    ∃ (H : V.val.toScheme.Modules) (_ : H.IsQuasicoherent) (_ : H.IsFiniteType)
      (_ : H.IsReflexive), Nonempty (((pushforward j).obj F).restrict V.val.ι ≅ H) := by
  let U := j.opensRange; let F' : U.toScheme.Modules := (pushforward j.isoOpensRange.hom).obj F
  have hF'iso := (pushforwardIsoRestrictFunctor j.isoOpensRange).app F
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
def isCoherentReflexive (X : Scheme.{u}) : ObjectProperty X.Modules :=
  fun M ↦ M.IsQuasicoherent ∧ M.IsFiniteType ∧ M.IsReflexive

/-- Characterization of membership in `isCoherentReflexive`. -/
@[simp]
theorem mem_isCoherentReflexive_iff (M : X.Modules) :
    isCoherentReflexive X M ↔ M.IsQuasicoherent ∧ M.IsFiniteType ∧ M.IsReflexive := Iff.rfl

/-- Equivalence between coherent reflexive `𝒪_X`-modules and coherent reflexive `𝒪_Y`-modules
when every point outside `j : Y ⟶ X` has depth ≥ 2 (Stacks, Proposition 31.13.12 (0EBJ)). -/
@[stacks 0EBJ]
def reflexiveExtensionEquivOfTwoLeDepth [IsLocallyNoetherian X] {Y : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x))) :
    (isCoherentReflexive X).FullSubcategory ≌ (isCoherentReflexive Y).FullSubcategory where
  functor :=
    { obj := fun M ↦
        have := M.property.1; have := M.property.2.1; have := M.property.2.2
        ⟨M.obj.restrict j, inferInstance, inferInstance, inferInstance⟩
      map f := ObjectProperty.homMk ((restrictFunctor j).map f.hom)
      map_id _ := (isCoherentReflexive Y).hom_ext (by simp)
      map_comp _ _ := (isCoherentReflexive Y).hom_ext (by simp) }
  inverse :=
    { obj := fun K ↦
        have := K.property.1; have := K.property.2.1; have := K.property.2.2
        ⟨(pushforward j).obj K.obj,
          isQuasicoherent_pushforward_of_isReflexive_of_two_le_depth j _ h,
          isFiniteType_pushforward_of_isReflexive_of_two_le_depth j _ h,
          isReflexive_pushforward_of_isReflexive_of_two_le_depth j _ h⟩
      map f := ObjectProperty.homMk ((pushforward j).map f.hom)
      map_id _ := (isCoherentReflexive X).hom_ext (by simp)
      map_comp _ _ := (isCoherentReflexive X).hom_ext (by simp) }
  unitIso := NatIso.ofComponents (fun M ↦
      have := M.property.1; have := M.property.2.1; have := M.property.2.2
      have := IsReflexive.isIso_restrictAdjunction_unit_app_of_two_le_depth M.obj j h
      (isCoherentReflexive X).isoMk (asIso ((restrictAdjunction j).unit.app M.obj)))
      fun _ ↦ (isCoherentReflexive X).hom_ext (by simp [Functor.comp_obj, Functor.comp_map])
  counitIso := NatIso.ofComponents (fun K ↦
      (isCoherentReflexive Y).isoMk (asIso ((restrictAdjunction j).counit.app K.obj)))
      fun _ ↦ (isCoherentReflexive Y).hom_ext (by simp [Functor.comp_obj, Functor.comp_map])
  functor_unitIso_comp M :=
    (isCoherentReflexive Y).hom_ext ((restrictAdjunction j).left_triangle_components M.obj)

/-- On objects, the forward functor of `reflexiveExtensionEquivOfTwoLeDepth` is restriction along
`j`. -/
@[simp]
theorem reflexiveExtensionEquivOfTwoLeDepth_functor_obj_obj [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))
    (M : (isCoherentReflexive X).FullSubcategory) :
    ((reflexiveExtensionEquivOfTwoLeDepth j h).functor.obj M).obj = M.obj.restrict j :=
  (rfl)

/-- On morphisms, the forward functor of `reflexiveExtensionEquivOfTwoLeDepth` acts by
`restrictFunctor j`. -/
@[simp]
theorem reflexiveExtensionEquivOfTwoLeDepth_functor_map_hom [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))
    {M N : (isCoherentReflexive X).FullSubcategory} (f : M ⟶ N) :
    ((reflexiveExtensionEquivOfTwoLeDepth j h).functor.map f).hom =
      eqToHom (reflexiveExtensionEquivOfTwoLeDepth_functor_obj_obj j h M) ≫
        (restrictFunctor j).map f.hom ≫
        eqToHom (reflexiveExtensionEquivOfTwoLeDepth_functor_obj_obj j h N).symm := by
  change (restrictFunctor j).map f.hom = 𝟙 _ ≫ (restrictFunctor j).map f.hom ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- On objects, the inverse functor of `reflexiveExtensionEquivOfTwoLeDepth` is pushforward along
`j`. -/
@[simp]
theorem reflexiveExtensionEquivOfTwoLeDepth_inverse_obj_obj [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))
    (K : (isCoherentReflexive Y).FullSubcategory) :
    ((reflexiveExtensionEquivOfTwoLeDepth j h).inverse.obj K).obj = (pushforward j).obj K.obj :=
  (rfl)

/-- On morphisms, the inverse functor of `reflexiveExtensionEquivOfTwoLeDepth` acts by
`pushforward j`. -/
@[simp]
theorem reflexiveExtensionEquivOfTwoLeDepth_inverse_map_hom [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))
    {K L : (isCoherentReflexive Y).FullSubcategory} (g : K ⟶ L) :
    ((reflexiveExtensionEquivOfTwoLeDepth j h).inverse.map g).hom =
      eqToHom (reflexiveExtensionEquivOfTwoLeDepth_inverse_obj_obj j h K) ≫
        (pushforward j).map g.hom ≫
        eqToHom (reflexiveExtensionEquivOfTwoLeDepth_inverse_obj_obj j h L).symm := by
  change (pushforward j).map g.hom = 𝟙 _ ≫ (pushforward j).map g.hom ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- The unit of `reflexiveExtensionEquivOfTwoLeDepth` has underlying morphism the unit of
`restrictAdjunction j`. -/
@[simp]
theorem reflexiveExtensionEquivOfTwoLeDepth_unitIso_hom_app_hom [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))
    (M : (isCoherentReflexive X).FullSubcategory) :
    ((reflexiveExtensionEquivOfTwoLeDepth j h).unitIso.hom.app M).hom =
      (restrictAdjunction j).unit.app M.obj ≫
        eqToHom (by simp : (pushforward j).obj (M.obj.restrict j) =
          (((reflexiveExtensionEquivOfTwoLeDepth j h).functor ⋙
            (reflexiveExtensionEquivOfTwoLeDepth j h).inverse).obj M).obj) :=
  (Category.comp_id _).symm

/-- The counit of `reflexiveExtensionEquivOfTwoLeDepth` has underlying morphism the counit of
`restrictAdjunction j`. -/
@[simp]
theorem reflexiveExtensionEquivOfTwoLeDepth_counitIso_hom_app_hom [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))
    (K : (isCoherentReflexive Y).FullSubcategory) :
    ((reflexiveExtensionEquivOfTwoLeDepth j h).counitIso.hom.app K).hom =
      eqToHom (by simp :
          (((reflexiveExtensionEquivOfTwoLeDepth j h).inverse ⋙
            (reflexiveExtensionEquivOfTwoLeDepth j h).functor).obj K).obj =
          ((pushforward j).obj K.obj).restrict j) ≫
        (restrictAdjunction j).counit.app K.obj := by
  change (restrictAdjunction j).counit.app K.obj = 𝟙 _ ≫ (restrictAdjunction j).counit.app K.obj
  simp only [Category.id_comp]

/-- Normal-scheme specialization of `reflexiveExtensionEquivOfTwoLeDepth` across codimension ≥ 2
(Stacks 0EBJ). -/
@[stacks 0EBJ]
def reflexiveExtensionEquivOfIsNormalScheme [IsLocallyNoetherian X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] {Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange, 2 ≤ Order.coheight x) :
    (isCoherentReflexive X).FullSubcategory ≌ (isCoherentReflexive Y).FullSubcategory :=
  reflexiveExtensionEquivOfTwoLeDepth j fun x hx ↦ IsNormalScheme.two_le_depth_stalk x (h x hx)

/-- `reflexiveExtensionEquivOfIsNormalScheme` is definitionally
`reflexiveExtensionEquivOfTwoLeDepth` with the depth bound supplied by
`IsNormalScheme.two_le_depth_stalk`. -/
@[simp]
theorem reflexiveExtensionEquivOfIsNormalScheme_eq [IsLocallyNoetherian X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] {Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange, 2 ≤ Order.coheight x) :
    reflexiveExtensionEquivOfIsNormalScheme j h =
      reflexiveExtensionEquivOfTwoLeDepth j fun x hx ↦
        IsNormalScheme.two_le_depth_stalk x (h x hx) :=
  (rfl)

end

end AlgebraicGeometry.Scheme.Modules
