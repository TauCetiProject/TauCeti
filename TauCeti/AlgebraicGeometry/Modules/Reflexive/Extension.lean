/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.CoherentHartogs.Basic
public import TauCeti.AlgebraicGeometry.Modules.Reflexive.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Unit
public import Mathlib.CategoryTheory.Adjunction.Restrict
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.RingTheory.Depth.Bijectivity
import TauCeti.RingTheory.Depth.Dual
import TauCeti.RingTheory.Localization.Module

/-!
# Hartogs extension for coherent reflexive sheaves

On a locally Noetherian scheme `X`, coherent reflexive `𝒪_X`-modules extend across an open
immersion `j : Y ⟶ X` when the local ring at every point outside its image has depth at least two
(Stacks, Proposition 31.13.12 (0EBJ)).

## Main declarations

* `IsReflexive.isIso_restrictAdjunction_unit_app_of_two_le_depth` and
  `IsReflexive.presheaf_map_leTop_bijective_of_two_le_depth` give the Hartogs isomorphism of sheaves
  and bijectivity on sections. The coheight variants apply on normal schemes.
* `isReflexive_reflexiveHull_of_two_le_depth` proves reflexivity of the double dual when the
  restriction of the original coherent module is reflexive.
* `isFiniteType_pushforward_of_isReflexive_of_two_le_depth` and
  `isReflexive_pushforward_of_isReflexive_of_two_le_depth` give coherence and reflexivity of
  pushforwards, using quasi-coherence of pushforward along quasi-compact open immersions.
* `reflexiveExtensionEquivOfTwoLeDepth` and `reflexiveExtensionEquivOfIsNormalScheme` give the
  resulting equivalences between coherent reflexive modules on `X` and on `Y`.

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
  let q : PrimeSpectrum Γ(X, V) := ⟨p, inferInstance⟩
  let y : V.val := ⟨V.property.fromSpec q, V.property.fromSpec_mem q⟩
  by_cases hy : y.val ∈ j.opensRange
  · exact Or.inl (((reflexiveHull M).bijective_localized_dual_eval_iff_isReflexive_stalk V p).mpr
      (isReflexive_stalk_of_isReflexive_restrict j (reflexiveHull M) hy))
  · exact Or.inr (depth_and_not_mem_associatedPrimes_of_two_le_stalk M V y p
      (V.property.isLocalization_stalk' q y.property)
      ((reflexiveHull M).isLocalizedModule_germₗ_fromSpec V.property q) (h y.val hy))

/-! ### Pushforward of coherent reflexive sheaves -/

private theorem exists_coherent_reflexive_restrict_pushforward_iso [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (F : Y.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] [F.IsReflexive] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))
    (V : X.affineOpens) :
    ∃ (H : V.val.toScheme.Modules) (_ : H.IsFiniteType) (_ : H.IsReflexive),
      Nonempty (((pushforward j).obj F).restrict V.val.ι ≅ H) := by
  let k := j ∣_ V.val
  let K := F.restrict (j ⁻¹ᵁ V.val).ι
  obtain ⟨G, _, _, ⟨eG⟩⟩ := exists_isFiniteType_restrict_iso k K
  let H := reflexiveHull G
  have hdepth : ∀ v ∉ k.opensRange, 2 ≤ IsLocalRing.depth (ModuleCat.of
      (V.val.toScheme.presheaf.stalk v) (V.val.toScheme.presheaf.stalk v)) := fun v hv ↦ by
    rw [(asIso (V.val.ι.stalkMap v)).commRingCatIsoToRingEquiv.symm.depth_self_eq]
    refine h (V.val.ι v) fun ⟨y, hy⟩ ↦ hv ?_
    have hyV : j y ∈ V.val := hy ▸ v.property
    refine ⟨⟨y, hyV⟩, ?_⟩
    exact Subtype.ext ((morphismRestrict_base_coe j V.val ⟨y, hyV⟩).trans hy)
  have := IsReflexive.of_iso eG.symm
  have := isReflexive_reflexiveHull_of_two_le_depth k G hdepth
  have := (isIso_restrictFunctor_map_doubleDualMap_iff k G).mpr inferInstance
  have := IsReflexive.isIso_restrictAdjunction_unit_app_of_two_le_depth H k hdepth
  exact ⟨H, inferInstance, inferInstance, ⟨(restrictPushforwardIso j V.val).app F ≪≫
    ((asIso ((restrictAdjunction k).unit.app H) ≪≫ (pushforward k).mapIso
      ((asIso ((restrictFunctor k).map (doubleDualMap G))).symm ≪≫ eG)).symm)⟩⟩

section Pushforward

variable [IsLocallyNoetherian X] {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
  (F : Y.Modules) [F.IsQuasicoherent] [F.IsFiniteType] [F.IsReflexive]
  (h : ∀ x ∉ j.opensRange,
    2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))

include h in
/-- Pushforward of a coherent reflexive module across depth ≥ 2 is finite type (Stacks 0EBJ). -/
@[stacks 0EBJ]
theorem isFiniteType_pushforward_of_isReflexive_of_two_le_depth :
    ((pushforward j).obj F).IsFiniteType :=
  TauCeti.AlgebraicGeometry.isFiniteType_of_isFiniteType_restrict_affineOpens _ fun V ↦ by
    obtain ⟨H, _, _, ⟨e⟩⟩ := exists_coherent_reflexive_restrict_pushforward_iso j F h V
    exact SheafOfModules.IsFiniteType.of_iso (R := V.val.toScheme.ringCatSheaf) e.symm

include h in
/-- Pushforward of a coherent reflexive module across depth ≥ 2 is reflexive (Stacks 0EBJ). -/
@[stacks 0EBJ]
theorem isReflexive_pushforward_of_isReflexive_of_two_le_depth :
    ((pushforward j).obj F).IsReflexive :=
  (isReflexive_iff_forall_affineOpens _).mpr fun V ↦ by
    obtain ⟨H, _, _, ⟨e⟩⟩ := exists_coherent_reflexive_restrict_pushforward_iso j F h V
    exact IsReflexive.of_iso e.symm

end Pushforward

/-! ### Equivalence of categories -/

/-- The object property of finitely presented reflexive `𝒪_X`-modules. On a locally
Noetherian scheme these are exactly the coherent reflexive modules. -/
def isFinitePresentationReflexive (X : Scheme.{u}) : ObjectProperty X.Modules :=
  fun M ↦ M.IsFinitePresentation ∧ M.IsReflexive

/-- Characterization of membership in `isFinitePresentationReflexive`. -/
@[simp]
theorem mem_isFinitePresentationReflexive_iff (M : X.Modules) :
    isFinitePresentationReflexive X M ↔ M.IsFinitePresentation ∧ M.IsReflexive :=
  Iff.rfl

section

variable {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
  (hL : ∀ M : (isFinitePresentationReflexive X).FullSubcategory,
    isFinitePresentationReflexive Y (M.obj.restrict j))
  (hR : ∀ K : (isFinitePresentationReflexive Y).FullSubcategory,
    isFinitePresentationReflexive X ((pushforward j).obj K.obj))

private theorem map_reflexiveRestrictAdjunction_unit_app
    (M : (isFinitePresentationReflexive X).FullSubcategory) :
    let P := isFinitePresentationReflexive X
    let Q := isFinitePresentationReflexive Y
    P.ι.map (((restrictAdjunction j).restrictFullyFaithful P.fullyFaithfulι Q.fullyFaithfulι
      (L := Q.lift (P.ι ⋙ restrictFunctor j) hL)
      (R := P.lift (Q.ι ⋙ pushforward j) hR) (Iso.refl _) (Iso.refl _)).unit.app M) =
        (restrictAdjunction j).unit.app M.obj := by
  intro P Q
  rw [Adjunction.map_restrictFullyFaithful_unit_app]
  -- The lift and inclusion hide the objects in the identity components. Expose the
  -- definitionally equal ambient objects so `map_id` and `comp_id` can match.
  change (restrictAdjunction j).unit.app M.obj ≫
    (pushforward j).map (𝟙 (M.obj.restrict j)) ≫ 𝟙 _ = _
  rw [(pushforward j).map_id, Category.comp_id]
  exact Category.comp_id ((restrictAdjunction j).unit.app M.obj)

private theorem map_reflexiveRestrictAdjunction_counit_app
    (K : (isFinitePresentationReflexive Y).FullSubcategory) :
    let P := isFinitePresentationReflexive X
    let Q := isFinitePresentationReflexive Y
    Q.ι.map (((restrictAdjunction j).restrictFullyFaithful P.fullyFaithfulι Q.fullyFaithfulι
      (L := Q.lift (P.ι ⋙ restrictFunctor j) hL)
      (R := P.lift (Q.ι ⋙ pushforward j) hR) (Iso.refl _) (Iso.refl _)).counit.app K) =
        (restrictAdjunction j).counit.app K.obj := by
  intro P Q
  rw [Adjunction.map_restrictFullyFaithful_counit_app]
  -- Reduce the lifted objects to their ambient forms so `map_id` and `id_comp` can match.
  change 𝟙 _ ≫ (restrictFunctor j).map (𝟙 ((pushforward j).obj K.obj)) ≫
    (restrictAdjunction j).counit.app K.obj = _
  rw [(restrictFunctor j).map_id, Category.id_comp, Category.id_comp]

end

-- The morphism and adjunction simp lemmas use the definitional object formulas in their types.
/-- Equivalence between coherent reflexive `𝒪_X`-modules and coherent reflexive `𝒪_Y`-modules
when every point outside `j : Y ⟶ X` has depth ≥ 2 (Stacks, Proposition 31.13.12 (0EBJ)). -/
@[expose, stacks 0EBJ]
def reflexiveExtensionEquivOfTwoLeDepth [IsLocallyNoetherian X] {Y : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x))) :
    (isFinitePresentationReflexive X).FullSubcategory ≌
      (isFinitePresentationReflexive Y).FullSubcategory :=
  let P := isFinitePresentationReflexive X
  let Q := isFinitePresentationReflexive Y
  let hL : ∀ M : P.FullSubcategory, Q ((P.ι ⋙ restrictFunctor j).obj M) := fun M ↦ by
    obtain ⟨_, _⟩ := (mem_isFinitePresentationReflexive_iff M.obj).mp M.property
    exact ⟨inferInstanceAs (M.obj.restrict j).IsFinitePresentation,
      inferInstanceAs (M.obj.restrict j).IsReflexive⟩
  let hR : ∀ K : Q.FullSubcategory, P ((Q.ι ⋙ pushforward j).obj K) := fun K ↦ by
    obtain ⟨_, _⟩ := (mem_isFinitePresentationReflexive_iff K.obj).mp K.property
    have := isQuasicoherent_pushforward K.obj j
    have := isFiniteType_pushforward_of_isReflexive_of_two_le_depth j K.obj h
    have hfp := (isPseudoCoherent_of_isLocallyNoetherian ((pushforward j).obj K.obj))
      |>.isFinitePresentation
    exact ⟨hfp, isReflexive_pushforward_of_isReflexive_of_two_le_depth j K.obj h⟩
  -- Composing either lift with the inclusion recovers the original functor definitionally.
  let adj := (restrictAdjunction j).restrictFullyFaithful P.fullyFaithfulι Q.fullyFaithfulι
    (L := Q.lift _ hL) (R := P.lift _ hR) (Iso.refl _) (Iso.refl _)
  have hunit (M : P.FullSubcategory) : IsIso (adj.unit.app M) := by
    obtain ⟨_, _⟩ := (mem_isFinitePresentationReflexive_iff M.obj).mp M.property
    have : IsIso (P.ι.map (adj.unit.app M)) := by
      rw [map_reflexiveRestrictAdjunction_unit_app j]
      exact IsReflexive.isIso_restrictAdjunction_unit_app_of_two_le_depth M.obj j h
    exact isIso_of_reflects_iso _ P.ι
  have hcounit (K : Q.FullSubcategory) : IsIso (adj.counit.app K) := by
    have : IsIso (Q.ι.map (adj.counit.app K)) := by
      rw [map_reflexiveRestrictAdjunction_counit_app j]
      infer_instance
    exact isIso_of_reflects_iso _ Q.ι
  adj.toEquivalence

/-- On objects, the forward functor of `reflexiveExtensionEquivOfTwoLeDepth` is restriction along
`j`. -/
@[simp]
theorem reflexiveExtensionEquivOfTwoLeDepth_functor_obj_obj [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))
    (M : (isFinitePresentationReflexive X).FullSubcategory) :
    ((reflexiveExtensionEquivOfTwoLeDepth j h).functor.obj M).obj = M.obj.restrict j :=
  (rfl)

/-- On morphisms, the forward functor of `reflexiveExtensionEquivOfTwoLeDepth` acts by
`restrictFunctor j`. -/
@[simp]
theorem reflexiveExtensionEquivOfTwoLeDepth_functor_map_hom [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))
    {M N : (isFinitePresentationReflexive X).FullSubcategory} (f : M ⟶ N) :
    ((reflexiveExtensionEquivOfTwoLeDepth j h).functor.map f).hom =
      (restrictFunctor j).map f.hom :=
  (rfl)

/-- On objects, the inverse functor of `reflexiveExtensionEquivOfTwoLeDepth` is pushforward along
`j`. -/
@[simp]
theorem reflexiveExtensionEquivOfTwoLeDepth_inverse_obj_obj [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))
    (K : (isFinitePresentationReflexive Y).FullSubcategory) :
    ((reflexiveExtensionEquivOfTwoLeDepth j h).inverse.obj K).obj = (pushforward j).obj K.obj :=
  (rfl)

/-- On morphisms, the inverse functor of `reflexiveExtensionEquivOfTwoLeDepth` acts by
`pushforward j`. -/
@[simp]
theorem reflexiveExtensionEquivOfTwoLeDepth_inverse_map_hom [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))
    {K L : (isFinitePresentationReflexive Y).FullSubcategory} (g : K ⟶ L) :
    ((reflexiveExtensionEquivOfTwoLeDepth j h).inverse.map g).hom =
      (pushforward j).map g.hom :=
  (rfl)

/-- The unit of `reflexiveExtensionEquivOfTwoLeDepth` has underlying morphism the unit of
`restrictAdjunction j`. -/
@[simp]
theorem reflexiveExtensionEquivOfTwoLeDepth_unitIso_hom_app_hom [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))
    (M : (isFinitePresentationReflexive X).FullSubcategory) :
    ((reflexiveExtensionEquivOfTwoLeDepth j h).unitIso.hom.app M).hom =
      (restrictAdjunction j).unit.app M.obj := by
  simp only [reflexiveExtensionEquivOfTwoLeDepth, Adjunction.toEquivalence_unitIso_hom_app]
  exact map_reflexiveRestrictAdjunction_unit_app j _ _ M

/-- The counit of `reflexiveExtensionEquivOfTwoLeDepth` has underlying morphism the counit of
`restrictAdjunction j`. -/
@[simp]
theorem reflexiveExtensionEquivOfTwoLeDepth_counitIso_hom_app_hom [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange,
      2 ≤ IsLocalRing.depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))
    (K : (isFinitePresentationReflexive Y).FullSubcategory) :
    ((reflexiveExtensionEquivOfTwoLeDepth j h).counitIso.hom.app K).hom =
      (restrictAdjunction j).counit.app K.obj := by
  simp only [reflexiveExtensionEquivOfTwoLeDepth, Adjunction.toEquivalence_counitIso_hom_app]
  exact map_reflexiveRestrictAdjunction_counit_app j _ _ K

/-- Normal-scheme specialization of `reflexiveExtensionEquivOfTwoLeDepth` across codimension ≥ 2
(Stacks 0EBJ). -/
@[stacks 0EBJ]
def reflexiveExtensionEquivOfIsNormalScheme [IsLocallyNoetherian X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] {Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (h : ∀ x ∉ j.opensRange, 2 ≤ Order.coheight x) :
    (isFinitePresentationReflexive X).FullSubcategory ≌
      (isFinitePresentationReflexive Y).FullSubcategory :=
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
