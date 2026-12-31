/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Open
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.ChartLocally
public import TauCeti.RingTheory.Huber.LocalizationTopology.BaseChange
public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Pair.Basic

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.UniversalProperty.Pair
import TauCeti.RingTheory.Huber.LocalizationTopology.FiniteType

/-!
# Completed presentations via `{1} / 1`

This module packages the `{1} / 1` completion of a sheafy presentation `(P, S)` into the
`CompleteAffinoidOpen` API (`PreAdicSpace.Affinoid.Complete.Open`), and uses it to replace the
target of any chart-local morphism of adic spaces with a complete Hausdorff affinoid chart:

* `CompleteAffinoidOpen.ofCompletion` and `toCompletionHom`: complete Hausdorff affinoid chart
  isomorphic to `Spa(A, A⁺)`, with `existsUnique_pairHom_comp_toCompletionHom` and
  `isTopologicallyFiniteType_toCompletionHom`.
* `CompleteAffinoidOpen.ofCompletionMap`: functorial `{1} / 1` completion of `φ : S → T`, with
  `pairComap_ofCompletionMap_comp_hom` and `isTopologicallyFiniteType_ofCompletionMap`.
* `TauCeti.AdicSpace.exists_complete_chart_of_chartLocally`: when `Q` cancels on the right into
  complete Hausdorff Huber pairs, every point of the source of a chart-locally `Q` morphism of adic
  spaces admits an affinoid chart in which both the target and source rings are complete and
  Hausdorff.
* `TauCeti.AdicSpace.exists_complete_openImmersion_chart_of_chartLocally` and
  `TauCeti.PreAdicSpace.chartLocally_of_forall_openImmersion_sq`: chart-local morphisms are
  described by squares of complete affinoid open immersions, whose images are charts in the sense
  of `chartLocally`
  (`TauCeti.PreAdicSpace.CompleteAffinoidOpen.exists_ofRestrict_comp_eq_of_pairComap_comp_hom`).
* `TauCeti.AdicSpace.exists_openImmersion_sq_over_rationalLocalization_of_chartLocally_comp`
  gives compatible charts for both maps of a chart-local composite.
* `TauCeti.AdicSpace.exists_openImmersion_over_rationalLocalization_of_chartLocally_comp`
  refines a prescribed chart for a chart-local composite. Its identity case is
  `TauCeti.AdicSpace.exists_openImmersion_over_rationalLocalization_of_chartLocally` and
  `TauCeti.AdicSpace.chartLocally_comp`: when `Q` is stable under composition, holds for rational
  localisations and cancels on the right, chart-locally `Q` morphisms of adic spaces admit charts
  over rational localisations of any target chart and are stable under composition. Under the same
  conditions, `TauCeti.AdicSpace.chartLocally_of_comp`: if `f ≫ g` is chart-locally `Q`, so is `f`.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217
  (1994), §2–§3.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Remarks 8.4 and 8.8, and
  Definition 8.48.
-/

public section

open CategoryTheory TopologicalSpace Topology

namespace TauCeti.PreAdicSpace.CompleteAffinoidOpen

open Huber Huber.PairOfDefinition ValuationSpectrum

universe u

section Single

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  {S : Pair A} (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus)
  (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
    (presentationLimitPresheaf P S.plus))

/-- Complete Hausdorff affinoid open `Spa(A⟨{1}/1⟩, A⟨{1}/1⟩⁺) ⟶ Spa(A, A⁺)` obtained by completing
a sheafy presentation `(P, S)` via the trivial rational localisation `R({1} / 1)`. -/
@[expose] noncomputable def ofCompletion : CompleteAffinoidOpen (presentationLimitPreAdicSpace
    P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hP) :=
  ofRationalLocalization P hP hsheaf (𝟙 _) ({1} : Finset A) 1 (by simp)

/-- Canonical Huber-pair morphism `S → (ofCompletion P hP hsheaf).pair` from a sheafy
presentation into its `{1} / 1` completion. -/
noncomputable def toCompletionHom : Pair.Hom S (ofCompletion P hP hsheaf).pair :=
  toRationalLocalizationHom P hP hsheaf (𝟙 _) ({1} : Finset A) 1 (by simp)

/-- Unfolding lemma for `CompleteAffinoidOpen.toCompletionHom`. -/
theorem toCompletionHom_def : toCompletionHom P hP hsheaf =
    toRationalLocalizationHom P hP hsheaf (𝟙 _) ({1} : Finset A) 1 (by simp) := by
  unfold toCompletionHom; rfl

/-- The structure morphism of `ofCompletion` is the morphism induced by `toCompletionHom`. -/
@[reassoc] theorem ofCompletion_hom : (ofCompletion P hP hsheaf).hom =
    presentationLimitPreAdicSpacePairComap P (ofCompletion P hP hsheaf).pairOfDefinition hP
      (ofCompletion P hP hsheaf).le_plus (ofCompletion P hP hsheaf).isSheaf
      (toCompletionHom P hP hsheaf) := by
  unfold ofCompletion toCompletionHom
  rw [ofRationalLocalization_hom, Category.comp_id, toRationalLocalizationComap_def]

/-- The structure morphism of `ofCompletion` is an isomorphism of pre-adic spaces. -/
instance isIso_ofCompletion_hom : IsIso (ofCompletion P hP hsheaf).hom := by
  let L := Localization.Away (1 : A)
  have hden := P.hasDenominatorPower_of_isOpen_span ({1} : Finset A) 1 L (by simp)
  let := P.locUniformSpace ({1} : Finset A) 1 L hden
  have := P.isUniformAddGroup_locUniformSpace ({1} : Finset A) 1 L hden
  have := P.isTopologicalRing_locUniformSpace ({1} : Finset A) 1 L hden
  have := P.isHuberRing_completion_locTopology ({1} : Finset A) 1 L hden
  obtain ⟨e, he⟩ := exists_iso_presentationLimitPreAdicSpaceComap_toCompletionLocHom_of_forall_mem
    P hP ({1} : Finset A) 1 L hden (by simp)
    (fun y ↦ by rw [rationalSubset_singleton_one]; exact y.property)
    (ofCompletion P hP hsheaf).isSheaf
  have hhom : e.hom = (ofCompletion P hP hsheaf).hom := by
    rw [he, ofCompletion_hom, presentationLimitPreAdicSpacePairComap_def, toCompletionHom_def,
      toRationalLocalizationHom_def]; rfl
  exact hhom ▸ (inferInstance : IsIso e.hom)

/-- Universal property of the `{1} / 1` completion for morphisms into complete separated Huber
pairs: every `φ : S → T` factors uniquely through `toCompletionHom`. -/
theorem existsUnique_pairHom_comp_toCompletionHom
    {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsHuberRing B] [CompleteSpace B] [T0Space B] {T : Pair B} (φ : Pair.Hom S T) :
    ∃! φ₁ : Pair.Hom (ofCompletion P hP hsheaf).pair T,
      φ₁.comp (toCompletionHom P hP hsheaf) = φ := by
  let L := Localization.Away (1 : A)
  have hden := P.hasDenominatorPower_of_isOpen_span ({1} : Finset A) 1 L (by simp)
  let _ := P.locUniformSpace ({1} : Finset A) 1 L hden
  have _ := P.isUniformAddGroup_locUniformSpace ({1} : Finset A) 1 L hden
  have _ := P.isTopologicalRing_locUniformSpace ({1} : Finset A) 1 L hden
  have _ := P.isHuberRing_completion_locTopology ({1} : Finset A) 1 L hden
  exact P.existsUnique_pairHom_of_forall_spaComap_mem_rationalSubset S hP ({1} : Finset A) 1 L
    hden φ fun w ↦ by
      rw [Set.mem_preimage, rationalSubset_singleton_one]
      exact (φ.spaComap w).property

/-- The canonical completion morphism `toCompletionHom` is topologically of finite type. -/
theorem isTopologicallyFiniteType_toCompletionHom :
    (toCompletionHom P hP hsheaf).IsTopologicallyFiniteType :=
  isTopologicallyFiniteType_toRationalLocalizationHom P hP hsheaf (𝟙 _) ({1} : Finset A) 1 (by simp)

end Single

variable {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  {S : Pair A} (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus)
  (hsheafA : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
    (presentationLimitPresheaf P S.plus))
  {T : Pair B} (P' : PairOfDefinition B) (hP' : P'.ringOfDefinition ≤ T.plus)
  (hsheafB : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
    (presentationLimitPresheaf P' T.plus))

/-- Canonical morphism of completed Huber pairs
`(ofCompletion P hP hsheafA).pair → (ofCompletion P' hP' hsheafB).pair` induced by a Huber-pair
morphism `φ : S → T` via `{1} / 1` rational base change. -/
noncomputable def ofCompletionMap (φ : Pair.Hom S T) :
    Pair.Hom (ofCompletion P hP hsheafA).pair (ofCompletion P' hP' hsheafB).pair :=
  P.completionLocPairMap S hP ({1} : Finset A) 1 (Localization.Away (1 : A))
    (P.hasDenominatorPower_of_isOpen_span _ 1 _ (by simp)) P' T hP' φ ({1} : Finset B) 1
    (Localization.Away (1 : B)) (P'.hasDenominatorPower_of_isOpen_span _ 1 _ (by simp))
    (map_one φ.toRingHom) (by simp)

/-- Naturality of `toCompletionHom` with respect to `ofCompletionMap` at the level of Huber
pairs. -/
theorem ofCompletionMap_comp_toCompletionHom (φ : Pair.Hom S T) :
    (ofCompletionMap P hP hsheafA P' hP' hsheafB φ).comp (toCompletionHom P hP hsheafA) =
      (toCompletionHom P' hP' hsheafB).comp φ := by
  unfold toCompletionHom; rw [toRationalLocalizationHom_def, toRationalLocalizationHom_def]
  exact P.completionLocPairMap_comp_toCompletionLocHom S hP ({1} : Finset A) 1
    (Localization.Away (1 : A)) (P.hasDenominatorPower_of_isOpen_span _ 1 _ (by simp)) P' T hP' φ
    ({1} : Finset B) 1 (Localization.Away (1 : B))
    (P'.hasDenominatorPower_of_isOpen_span _ 1 _ (by simp)) (map_one φ.toRingHom) (by simp)

/-- **Commuting completion square**: `pairComap` of `ofCompletionMap` intertwines the completion
isomorphisms `(ofCompletion ...).hom` with `presentationLimitPreAdicSpacePairComap`. -/
@[reassoc] theorem pairComap_ofCompletionMap_comp_hom (φ : Pair.Hom S T) :
    (ofCompletion P hP hsheafA).pairComap (ofCompletion P' hP' hsheafB)
        (ofCompletionMap P hP hsheafA P' hP' hsheafB φ) ≫ (ofCompletion P hP hsheafA).hom =
      (ofCompletion P' hP' hsheafB).hom ≫
        presentationLimitPreAdicSpacePairComap P P' hP hP' hsheafB φ := by
  rw [ofCompletion_hom, ofCompletion_hom, pairComap,
    ← presentationLimitPreAdicSpacePairComap_comp, ← presentationLimitPreAdicSpacePairComap_comp,
    ofCompletionMap_comp_toCompletionHom]

/-- `ofCompletionMap` preserves `Pair.Hom.IsTopologicallyFiniteType`. -/
theorem isTopologicallyFiniteType_ofCompletionMap (φ : Pair.Hom S T)
    (hφ : φ.IsTopologicallyFiniteType) :
    (ofCompletionMap P hP hsheafA P' hP' hsheafB φ).IsTopologicallyFiniteType :=
  P.isTopologicallyFiniteType_completionLocPairMap S hP ({1} : Finset A) 1 (Localization.Away 1)
    (P.hasDenominatorPower_of_isOpen_span _ 1 _ (by simp)) P' T hP' φ ({1} : Finset B) 1
    (Localization.Away 1) (P'.hasDenominatorPower_of_isOpen_span _ 1 _ (by simp))
    (map_one φ.toRingHom) (by simp) hφ (by simp)

end TauCeti.PreAdicSpace.CompleteAffinoidOpen

namespace TauCeti.AdicSpace

open Huber PairOfDefinition PreAdicSpace ValuationSpectrum

universe u

/-- **Complete Hausdorff charts for chart-local morphisms of adic spaces**: if `Q` is a property of
morphisms of Huber pairs that cancels on the right along morphisms topologically of finite type
(`ιA.IsTopologicallyFiniteType → Q (φ₁.comp ιA) → Q φ₁`) whenever `S₁` and `T` are complete
Hausdorff Huber pairs, then every point `x` of the source of a morphism `f : X ⟶ Y` of adic spaces
satisfying `chartLocally Q f.hom` admits an affinoid chart `(U, V)` around `x` in which both the
target ring `A` and the source ring `B` are complete and Hausdorff and the inducing Huber pair
morphism satisfies `Q`. -/
theorem exists_complete_chart_of_chartLocally
    (Q : ∀ {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
      {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
      {S : Pair A} {T : Pair B}, Pair.Hom S T → Prop)
    (hQ : ∀ {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
      {S : Pair A}
      {A₁ : Type u} [CommRing A₁] [UniformSpace A₁] [IsUniformAddGroup A₁]
      [IsTopologicalRing A₁] [CompleteSpace A₁] [T2Space A₁] [IsHuberRing A₁] {S₁ : Pair A₁}
      {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
      [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsHuberRing B] {T : Pair B}
      {ιA : Pair.Hom S S₁} {φ₁ : Pair.Hom S₁ T},
      ιA.IsTopologicallyFiniteType → Q (φ₁.comp ιA) → Q φ₁)
    {X Y : AdicSpace.{u}} {f : X ⟶ Y} (hf : chartLocally Q f.hom) (x : X.obj) :
    ∃ (U : Opens X.obj) (_ : x ∈ U) (V : Opens Y.obj) (_ : U ≤ (Opens.map f.hom.base).obj V)
      (A : Type u) (_ : CommRing A) (_ : UniformSpace A) (_ : IsUniformAddGroup A)
      (_ : IsTopologicalRing A) (_ : CompleteSpace A) (_ : T2Space A) (_ : IsHuberRing A)
      (S : Pair A) (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus)
      (B : Type u) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : CompleteSpace B) (_ : T2Space B) (_ : IsHuberRing B)
      (T : Pair B) (P' : PairOfDefinition B) (hP' : P'.ringOfDefinition ≤ T.plus)
      (φ : Pair.Hom S T) (_ : Q φ)
      (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
        (presentationLimitPresheaf P' T.plus))
      (eU : X.obj.restrict U.isOpenEmbedding ≅
        presentationLimitPreAdicSpace P' T.plus T.isRingOfIntegralElements.isPowerBounded_of_mem
          hP')
      (eV : Y.obj.restrict V.isOpenEmbedding ≅
        presentationLimitPreAdicSpace P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem
          hP),
      X.obj.ofRestrict _ ≫ f.hom =
        eU.hom ≫ presentationLimitPreAdicSpaceComap φ.toRingHom φ.continuous_toRingHom
          φ.map_mem_plus S.isRingOfIntegralElements.isPowerBounded_of_mem
          T.isRingOfIntegralElements.isPowerBounded_of_mem hP hP' hsheaf ≫
          eV.inv ≫ Y.obj.ofRestrict _ := by
  classical
  obtain ⟨U, hxU, V, hUV, A, _, _, _, _, S, P, hP, B, _, _, _, _, _, _, _, T, P', hP', φ, hφ,
    hsheafB, eU, eV, hfac⟩ := (chartLocally_iff f.hom).mp hf x
  -- 1. Form the `{1} / 1` completion `C` of `(A, S)`.
  have hsheafA : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus) :=
    isSheaf_of_restrict_iso P hP eV
  let C := CompleteAffinoidOpen.ofCompletion P hP hsheafA
  -- 2. Since `B` is already complete and Hausdorff, factor `φ : S → T` directly through `C`.
  obtain ⟨φ₁, hcomp, -⟩ :=
    CompleteAffinoidOpen.existsUnique_pairHom_comp_toCompletionHom P hP hsheafA φ
  have hφ₁ : Q φ₁ :=
    hQ (CompleteAffinoidOpen.isTopologicallyFiniteType_toCompletionHom P hP hsheafA)
      (hcomp.symm ▸ hφ)
  -- 3. `C.hom : C.space ⟶ Spa(A, S⁺)` is an isomorphism compatible with `toCompletionHom`.
  let eA : C.space ≅ presentationLimitPreAdicSpace P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP := asIso C.hom
  have hfac₁ : presentationLimitPreAdicSpaceComap φ.toRingHom φ.continuous_toRingHom
      φ.map_mem_plus S.isRingOfIntegralElements.isPowerBounded_of_mem
      T.isRingOfIntegralElements.isPowerBounded_of_mem hP hP' hsheafB =
      presentationLimitPreAdicSpaceComap φ₁.toRingHom φ₁.continuous_toRingHom
        φ₁.map_mem_plus C.pair.isRingOfIntegralElements.isPowerBounded_of_mem
        T.isRingOfIntegralElements.isPowerBounded_of_mem C.le_plus hP' hsheafB ≫ eA.hom := by
    rw [← presentationLimitPreAdicSpacePairComap_def, ← presentationLimitPreAdicSpacePairComap_def,
      asIso_hom, CompleteAffinoidOpen.ofCompletion_hom,
      ← presentationLimitPreAdicSpacePairComap_comp, hcomp]
  refine ⟨U, hxU, V, hUV, C.Ring, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, C.pair, C.pairOfDefinition, C.le_plus,
    B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, T, P', hP', φ₁, hφ₁, hsheafB, eU, eV ≪≫ eA.symm, ?_⟩
  rw [Iso.trans_inv, Iso.symm_inv, hfac, hfac₁]
  simp only [Category.assoc]

end TauCeti.AdicSpace

/-! ### Open-immersion charts of chart-local morphisms -/

namespace TauCeti.PreAdicSpace

open Huber ValuationSpectrum

universe u

/-- **Restriction charts of an open-immersion square**: if `f : X ⟶ Y` is induced by a morphism of
Huber pairs `φ : CY.pair → CX.pair` over complete affinoid open immersions `CX` and `CY`, then on
the opens `U` and `V` that are their images, `f` restricted to `X|_U ⟶ Y|_V` is the morphism
`Spa(φ)`, for isomorphisms `X|_U ≅ Spa(CX.pair)` and `Y|_V ≅ Spa(CY.pair)`. This is the shape of
the charts of `TauCeti.PreAdicSpace.chartLocally`. -/
theorem CompleteAffinoidOpen.exists_ofRestrict_comp_eq_of_pairComap_comp_hom
    {X Y : PreAdicSpace.{u}} {f : X ⟶ Y} (CY : CompleteAffinoidOpen Y)
    (CX : CompleteAffinoidOpen X) (φ : Pair.Hom CY.pair CX.pair)
    (hsq : CY.pairComap CX φ ≫ CY.hom = CX.hom ≫ f) {U : Opens X}
    (hU : (U : Set X) = Set.range CX.hom.base) {V : Opens Y}
    (hV : (V : Set Y) = Set.range CY.hom.base) :
    ∃ (eU : X.restrict U.isOpenEmbedding ≅ CX.space) (eV : Y.restrict V.isOpenEmbedding ≅ CY.space),
      X.ofRestrict U.isOpenEmbedding ≫ f =
        eU.hom ≫ presentationLimitPreAdicSpaceComap φ.toRingHom φ.continuous_toRingHom
          φ.map_mem_plus CY.pair.isRingOfIntegralElements.isPowerBounded_of_mem
          CX.pair.isRingOfIntegralElements.isPowerBounded_of_mem CY.le_plus CX.le_plus
          CX.isSheaf ≫ eV.inv ≫ Y.ofRestrict V.isOpenEmbedding := by
  let eU := IsOpenImmersion.isoOfRangeEq (X.ofRestrict U.isOpenEmbedding) CX.hom
    ((Opens.set_range_inclusion' U).trans hU)
  let eV := IsOpenImmersion.isoOfRangeEq (Y.ofRestrict V.isOpenEmbedding) CY.hom
    ((Opens.set_range_inclusion' V).trans hV)
  have heU : eU.hom ≫ CX.hom = X.ofRestrict U.isOpenEmbedding :=
    IsOpenImmersion.isoOfRangeEq_hom_comp ..
  have heV : eV.inv ≫ Y.ofRestrict V.isOpenEmbedding = CY.hom :=
    IsOpenImmersion.isoOfRangeEq_inv_comp ..
  refine ⟨eU, eV, ?_⟩
  rw [heV, ← presentationLimitPreAdicSpacePairComap_def, hsq, ← Category.assoc, heU]

/-- **Open-immersion chart criterion for `chartLocally`**: a morphism `f : X ⟶ Y` of pre-adic
spaces is chart-locally `Q` if every point `x` of `X` lies in a complete affinoid open immersion
`CX` mapped by `f` into a complete affinoid open immersion `CY`, over which `f` is induced by a
morphism of Huber pairs `CY.pair → CX.pair` satisfying `Q`. -/
theorem chartLocally_of_forall_openImmersion_sq
    {Q : ∀ {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
      {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
      {S : Pair A} {T : Pair B}, Pair.Hom S T → Prop}
    {X Y : PreAdicSpace.{u}} {f : X ⟶ Y}
    (h : ∀ x : X, ∃ (CY : CompleteAffinoidOpen Y) (CX : CompleteAffinoidOpen X)
      (φ : Pair.Hom CY.pair CX.pair) (_ : Q φ) (b₀ : CX.space),
      CX.hom.base b₀ = x ∧ CY.pairComap CX φ ≫ CY.hom = CX.hom ≫ f) :
    chartLocally Q f := by
  refine (chartLocally_iff f).mpr fun x ↦ ?_
  obtain ⟨CY, CX, φ, hφ, b₀, hb₀, hsq⟩ := h x
  -- the charts are the ranges of the two open immersions
  let U : Opens X := ⟨Set.range CX.hom.base, CX.hom.isOpenEmbedding.isOpen_range⟩
  let V : Opens Y := ⟨Set.range CY.hom.base, CY.hom.isOpenEmbedding.isOpen_range⟩
  obtain ⟨eU, eV, hfac⟩ :=
    CompleteAffinoidOpen.exists_ofRestrict_comp_eq_of_pairComap_comp_hom CY CX φ hsq
      (U := U) rfl (V := V) rfl
  exact ⟨U, ⟨b₀, hb₀⟩, V, fun _ ⟨b, hb⟩ ↦
      hb ▸ ⟨(CY.pairComap CX φ).base b, CY.pairComap_comp_hom_base CX φ hsq b⟩,
    CY.Ring, inferInstance, inferInstance, inferInstance, inferInstance, CY.pair,
    CY.pairOfDefinition, CY.le_plus, CX.Ring, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, CX.pair, CX.pairOfDefinition,
    CX.le_plus, φ, hφ, CX.isSheaf, eU, eV, hfac⟩

end TauCeti.PreAdicSpace

namespace TauCeti.AdicSpace

open Huber PreAdicSpace CompleteAffinoidOpen ValuationSpectrum

universe u

section OpenImmersionCharts

variable (Q : ∀ {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsHuberRing A] {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  [IsHuberRing B] {S : Pair A} {T : Pair B}, Pair.Hom S T → Prop)

/-- **Open-immersion charts of chart-local morphisms of adic spaces**: if `Q` cancels on the right
as in `TauCeti.AdicSpace.exists_complete_chart_of_chartLocally`, then every point `x` of the source
of a chart-locally `Q` morphism `f : X ⟶ Y` lies in a complete affinoid open immersion `CX` mapped
by `f` into a complete affinoid open immersion `CY`, over which `f` is induced by a morphism of
Huber pairs `CY.pair → CX.pair` satisfying `Q`. -/
theorem exists_complete_openImmersion_chart_of_chartLocally
    (hQ : ∀ {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
      {S : Pair A}
      {A₁ : Type u} [CommRing A₁] [UniformSpace A₁] [IsUniformAddGroup A₁]
      [IsTopologicalRing A₁] [CompleteSpace A₁] [T2Space A₁] [IsHuberRing A₁] {S₁ : Pair A₁}
      {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
      [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsHuberRing B] {T : Pair B}
      {ιA : Pair.Hom S S₁} {φ₁ : Pair.Hom S₁ T},
      ιA.IsTopologicallyFiniteType → Q (φ₁.comp ιA) → Q φ₁)
    {X Y : AdicSpace.{u}} {f : X ⟶ Y} (hf : chartLocally Q f.hom) (x : X.obj) :
    ∃ (CY : CompleteAffinoidOpen Y.obj) (CX : CompleteAffinoidOpen X.obj)
      (φ : Pair.Hom CY.pair CX.pair) (_ : Q φ) (b₀ : CX.space),
      CX.hom.base b₀ = x ∧ CY.pairComap CX φ ≫ CY.hom = CX.hom ≫ f.hom := by
  obtain ⟨U, hxU, V, -, A, _, _, _, _, _, _, _, S, P, hP, B, _, _, _, _, _, _, _, T, P', hP',
    φ, hφ, hsheafB, eU, eV, hfac⟩ := exists_complete_chart_of_chartLocally Q hQ hf x
  have hsheafA := isSheaf_of_restrict_iso P hP eV
  exact ⟨ofRestrictIso S P hP hsheafA eV, ofRestrictIso T P' hP' hsheafB eU, φ, hφ,
    eU.hom.base ⟨x, hxU⟩, ofRestrictIso_hom_base T P' hP' hsheafB eU hxU,
    ofRestrictIso_pairComap_comp_hom S P hP hsheafA eV T P' hP' hsheafB eU φ hfac⟩

variable {Q}
  (hQcomp : ∀ {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsHuberRing A] {S : Pair A} {B : Type u} [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] [IsHuberRing B] {T : Pair B} {C : Type u} [CommRing C]
    [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C] {U : Pair C}
    {α : Pair.Hom S T} {β : Pair.Hom T U}, Q α → Q β → Q (β.comp α))
  (hQloc : ∀ {X : PreAdicSpace.{u}} (C : CompleteAffinoidOpen X) (T : Finset C.Ring) (s : C.Ring)
    (hT : IsOpen (Ideal.span (T : Set C.Ring) : Set C.Ring)), Q (C.rationalLocalizationHom T s hT))
  (hQc : ∀ {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsHuberRing A] {S : Pair A} {B : Type u} [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] [IsHuberRing B] {T : Pair B} {C : Type u} [CommRing C]
    [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C] [CompleteSpace C] [T2Space C]
    [IsHuberRing C] {U : Pair C} {α : Pair.Hom S T} {β : Pair.Hom T U}, Q (β.comp α) → Q β)
include hQcomp hQloc hQc

/-- Refine a prescribed chart of `Y` at `f(x)` for a chart-locally `Q` composite `f ≫ g`.
Keep the point of the refined chart, both commuting squares and the property `Q` of the
composite map of Huber pairs. -/
theorem exists_openImmersion_sq_over_rationalLocalization_of_chartLocally_comp
    {X Y Z : AdicSpace.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : chartLocally Q (f ≫ g).hom) (CY : CompleteAffinoidOpen Y.obj) (x : X.obj)
    {a₀ : CY.space} (ha₀ : CY.hom.base a₀ = f.hom.base x) : ∃ (TA : Finset CY.Ring) (sA : CY.Ring)
      (hTA : IsOpen (Ideal.span (TA : Set CY.Ring) : Set CY.Ring)),
      a₀ ∈ spaBasicOpen CY.pair.plus TA sA ∧
      let CY₁ := CY.rationalLocalization TA sA hTA
      ∃ (CZ : CompleteAffinoidOpen Z.obj) (CX : CompleteAffinoidOpen X.obj)
        (α : Pair.Hom CZ.pair CY₁.pair) (β : Pair.Hom CY₁.pair CX.pair)
        (a₁ : CY₁.space) (c₁ : CX.space),
        CY₁.hom.base a₁ = f.hom.base x ∧ CX.hom.base c₁ = x ∧
        CZ.pairComap CY₁ α ≫ CZ.hom = CY₁.hom ≫ g.hom ∧
        CY₁.pairComap CX β ≫ CY₁.hom = CX.hom ≫ f.hom ∧ Q (β.comp α) := by
  obtain ⟨CZ, CX, χ, hχ, c₀, hc₀, hsq_fg⟩ :=
    exists_complete_openImmersion_chart_of_chartLocally Q (fun _ h ↦ hQc h) hfg x
  obtain ⟨TA, sA, hTA, ha₀R, a₁, α, ha₁, hsq_g⟩ := exists_ofRationalLocalization_lift
    CY.pairOfDefinition CY.le_plus CY.isSheaf CY.hom CZ g.hom
    (a₀ := a₀) (d₀ := (CZ.pairComap CX χ).base c₀)
    (by rw [PreAdicSpace.comp_base_apply, ha₀,
      CZ.pairComap_comp_hom_base_comp CX χ (f := f.hom) (g := g.hom) hsq_fg hc₀])
  let CY₁ := CY.rationalLocalization TA sA hTA
  obtain ⟨TC, sC, hTC, β, c₁, hc₁, hsq_f, hβα⟩ := exists_rationalLocalization_lift_sq
    (f := f.hom) (g := g.hom) CZ CY₁ CX α χ (ha₁.trans ha₀) hc₀ hsq_g hsq_fg
  exact ⟨TA, sA, hTA, ha₀R, CZ, CX.rationalLocalization TC sC hTC, α, β, a₁, c₁,
    ha₁.trans ha₀, hc₁, hsq_g, hsq_f, hβα ▸ hQcomp hχ (hQloc CX TC sC hTC)⟩

/-- Refine a prescribed target chart for `f` when the composite `f ≫ g` is chart-locally
`Q`. The refined chart of the source and the rational localisation of the target chart
present `f` by a map of Huber pairs satisfying `Q`. -/
theorem exists_openImmersion_over_rationalLocalization_of_chartLocally_comp
    {X Y Z : AdicSpace.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : chartLocally Q (f ≫ g).hom) (CY : CompleteAffinoidOpen Y.obj) (x : X.obj)
    {a₀ : CY.space} (ha₀ : CY.hom.base a₀ = f.hom.base x) : ∃ (TA : Finset CY.Ring) (sA : CY.Ring)
      (hTA : IsOpen (Ideal.span (TA : Set CY.Ring) : Set CY.Ring)),
      a₀ ∈ spaBasicOpen CY.pair.plus TA sA ∧
      let CY₁ := CY.rationalLocalization TA sA hTA
      ∃ (CX : CompleteAffinoidOpen X.obj) (β : Pair.Hom CY₁.pair CX.pair) (_ : Q β)
        (c₀ : CX.space), CX.hom.base c₀ = x ∧ CY₁.pairComap CX β ≫ CY₁.hom = CX.hom ≫ f.hom := by
  obtain ⟨TA, sA, hTA, ha₀R, _, CX, _, β, _, c₁, _, hc₁, _, hsq_f, hβα⟩ :=
    exists_openImmersion_sq_over_rationalLocalization_of_chartLocally_comp
      hQcomp hQloc hQc hfg CY x ha₀
  exact ⟨TA, sA, hTA, ha₀R, CX, β, hQc hβα, c₁, hc₁, hsq_f⟩

/-- **Chart refinement over a prescribed target chart**: let `Q` be stable under composition,
satisfied by the canonical maps to rational localisations of complete affinoid charts, and
cancelling on the right into complete Hausdorff Huber pairs. Given a chart-locally `Q` morphism
`f : X ⟶ Y` of adic spaces, a complete affinoid open `CY` of `Y` and a point `x` of `X` with
`f(x)` the image of `a₀ ∈ CY.space`, there are a rational localisation `CY₁` of `CY` containing
`a₀` and a complete affinoid open `CX` of `X` containing `x` over which `f` is induced by a
morphism of Huber pairs `CY₁.pair → CX.pair` satisfying `Q`. -/
theorem exists_openImmersion_over_rationalLocalization_of_chartLocally {X Y : AdicSpace.{u}}
    {f : X ⟶ Y} (hf : chartLocally Q f.hom) (CY : CompleteAffinoidOpen Y.obj) (x : X.obj)
    {a₀ : CY.space} (ha₀ : CY.hom.base a₀ = f.hom.base x) : ∃ (TA : Finset CY.Ring) (sA : CY.Ring)
      (hTA : IsOpen (Ideal.span (TA : Set CY.Ring) : Set CY.Ring)),
      a₀ ∈ spaBasicOpen CY.pair.plus TA sA ∧
      let CY₁ := CY.rationalLocalization TA sA hTA
      ∃ (CX : CompleteAffinoidOpen X.obj) (β : Pair.Hom CY₁.pair CX.pair) (_ : Q β)
        (c₀ : CX.space), CX.hom.base c₀ = x ∧ CY₁.pairComap CX β ≫ CY₁.hom = CX.hom ≫ f.hom := by
  exact exists_openImmersion_over_rationalLocalization_of_chartLocally_comp
    (g := 𝟙 Y) hQcomp hQloc hQc (by simpa using hf) CY x ha₀

/-- **Composition of chart-local morphisms of adic spaces**: if `Q` is stable under composition,
satisfied by the canonical maps to rational localisations of complete affinoid charts, and
cancels on the right into complete Hausdorff Huber pairs, then the composite of chart-locally `Q`
morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` of adic spaces is chart-locally `Q`. -/
theorem chartLocally_comp {X Y Z : AdicSpace.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : chartLocally Q f.hom) (hg : chartLocally Q g.hom) : chartLocally Q (f ≫ g).hom := by
  refine chartLocally_of_forall_openImmersion_sq fun x ↦ ?_
  obtain ⟨CZ, CY, ψ, hψ, b₀, hb₀, hsq_g⟩ :=
    exists_complete_openImmersion_chart_of_chartLocally Q (fun _ h ↦ hQc h) hg (f.hom.base x)
  obtain ⟨TB, sB, hTB, -, CX, β, hβ, c₀, hc₀, hsq_f⟩ :=
    exists_openImmersion_over_rationalLocalization_of_chartLocally hQcomp hQloc hQc hf CY x hb₀
  exact ⟨CZ, CX, β.comp ((CY.rationalLocalizationHom TB sB hTB).comp ψ),
    hQcomp (hQcomp hψ (hQloc CY TB sB hTB)) hβ, c₀, hc₀, by
      rw [ObjectProperty.FullSubcategory.comp_hom]
      exact CZ.pairComap_comp_rationalLocalization_sq CY hTB CX ψ β hsq_g hsq_f⟩

/-- **Right-cancellation of chart-local morphisms of adic spaces**: if `Q` is stable under
composition, satisfied by the canonical maps to rational localisations of complete affinoid charts,
and cancels on the right into complete Hausdorff Huber pairs, then `f : X ⟶ Y` is chart-locally `Q`
as soon as a composite `f ≫ g` is. Nothing is assumed on `g : Y ⟶ Z`. -/
theorem chartLocally_of_comp {X Y Z : AdicSpace.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : chartLocally Q (f ≫ g).hom) : chartLocally Q f.hom := by
  refine chartLocally_of_forall_openImmersion_sq fun x ↦ ?_
  obtain ⟨CY, a₀, ha₀⟩ := exists_mem_range_hom_base Y.property.isLocallyAffinoid
    Y.property.isSheafy (f.hom.base x)
  obtain ⟨TA, sA, hTA, -, CX, β, hβ, c₀, hc₀, hsq⟩ :=
    exists_openImmersion_over_rationalLocalization_of_chartLocally_comp
      hQcomp hQloc hQc hfg CY x ha₀
  exact ⟨CY.rationalLocalization TA sA hTA, CX, β, hβ, c₀, hc₀, hsq⟩

end OpenImmersionCharts

end TauCeti.AdicSpace
