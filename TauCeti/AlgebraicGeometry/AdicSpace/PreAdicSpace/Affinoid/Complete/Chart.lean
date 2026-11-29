/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Open
public import TauCeti.RingTheory.Huber.LocalizationTopology.BaseChange
public import TauCeti.RingTheory.Huber.NoetherianType.HuberStandard

import TauCeti.RingTheory.Huber.LocalizationTopology.FiniteType
import TauCeti.RingTheory.Huber.NoetherianType.TopologicallyFiniteType
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Cancel
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Comp

/-!
# Completed presentations via `{1} / 1`

This module packages the trivial `{1} / 1` rational-localisation completion of a sheafy
presentation `(P, S)` into a `CompleteAffinoidOpen` interface built on
`TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Open`:

* **Completed presentations**: `CompleteAffinoidOpen.ofCompletion` produces a complete Hausdorff
  sheafy `CompleteAffinoidOpen` over `Spa(A, A⁺)`, with canonical pair morphism
  `CompleteAffinoidOpen.toCompletionHom`, isomorphism `isIso_ofCompletion_hom`, surjectivity on
  underlying points (`range_ofCompletion_hom_base`), ascent of Huber's standing class
  (`isHuberStandard_ofCompletion`), and finite-type / discrete finite-presentation lemmas
  (`isTopologicallyFiniteType_toCompletionHom`, `finitePresentation_toCompletionHom`).
* **Functoriality and commuting completion square**: `CompleteAffinoidOpen.ofCompletionMap` lifts
  any Huber-pair morphism `φ : S → T` between sheafy presentations to a morphism between their
  `{1} / 1` completions, obeying functoriality (`ofCompletionMap_id`, `ofCompletionMap_comp`),
  naturality (`ofCompletionMap_comp_toCompletionHom`), the commuting-square law
  (`pairComap_ofCompletionMap_comp_hom`), preservation of topological finite type
  (`isTopologicallyFiniteType_ofCompletionMap`), and conditional discrete algebraic finite
  presentation (`finitePresentation_ofCompletionMap_of_discreteTopology`): under
  `IsHuberStandard A`, `φ.IsTopologicallyFiniteType`,
  `DiscreteTopology A → φ.toRingHom.FinitePresentation` (so `φ` is finitely presented whenever
  the original base `A` is discrete), and discrete completed base
  `(ofCompletion P hP hsheafA).Ring`, `ofCompletionMap ... φ` is finitely presented.
* **Rational-localisation finiteness transfer**:
  `isTopologicallyFiniteType_and_finitePresentation_of_comp_rationalLocalization` transfers
  `IsTopologicallyFiniteType` and conditional discrete `FinitePresentation` across a chart
  factorisation into a rational localisation.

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
noncomputable def ofCompletion :
    CompleteAffinoidOpen (presentationLimitPreAdicSpace P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP) :=
  ofRationalLocalization P hP hsheaf (𝟙 _) ({1} : Finset A) 1 (by simp)

/-- Canonical Huber-pair morphism `S → (ofCompletion P hP hsheaf).pair` from a sheafy
presentation into its `{1} / 1` completion. -/
noncomputable def toCompletionHom : Pair.Hom S (ofCompletion P hP hsheaf).pair :=
  toRationalLocalizationHom P hP hsheaf (𝟙 _) ({1} : Finset A) 1 (by simp)

/-- The structure morphism of `ofCompletion` is the morphism induced by `toCompletionHom`. -/
@[reassoc]
theorem ofCompletion_hom :
    (ofCompletion P hP hsheaf).hom =
      presentationLimitPreAdicSpacePairComap P (ofCompletion P hP hsheaf).pairOfDefinition hP
        (ofCompletion P hP hsheaf).le_plus (ofCompletion P hP hsheaf).isSheaf
        (toCompletionHom P hP hsheaf) := by
  unfold ofCompletion toCompletionHom
  rw [ofRationalLocalization_hom, Category.comp_id]

/-- The structure morphism of `ofCompletion` is surjective on underlying points. -/
@[simp]
theorem range_ofCompletion_hom_base :
    Set.range (ofCompletion P hP hsheaf).hom.base = Set.univ := by
  rw [ofCompletion_hom]
  exact (range_toRationalLocalizationComap_base P hP hsheaf (𝟙 _) ({1} : Finset A) 1
    (by simp)).trans (by rw [spaBasicOpen_singleton_one, Opens.coe_top]; rfl)

/-- The structure morphism of `ofCompletion` is an isomorphism of pre-adic spaces. -/
instance isIso_ofCompletion_hom : IsIso (ofCompletion P hP hsheaf).hom := by
  let L := Localization.Away (1 : A)
  have hden := P.hasDenominatorPower_of_isOpen_span ({1} : Finset A) 1 L (by simp)
  let _ := P.locUniformSpace ({1} : Finset A) 1 L hden
  let _ := P.isUniformAddGroup_locUniformSpace ({1} : Finset A) 1 L hden
  let _ := P.isTopologicalRing_locUniformSpace ({1} : Finset A) 1 L hden
  let _ := P.isHuberRing_completion_locTopology ({1} : Finset A) 1 L hden
  obtain ⟨e, he⟩ := exists_iso_presentationLimitPreAdicSpaceComap_toCompletionLocHom_of_forall_mem
    P hP ({1} : Finset A) 1 L hden (by simp)
    (fun y ↦ by rw [rationalSubset_singleton_one]; exact y.property)
    (ofCompletion P hP hsheaf).isSheaf
  have hhom : e.hom = (ofCompletion P hP hsheaf).hom := by
    rw [he, ofCompletion_hom, presentationLimitPreAdicSpacePairComap_def, toCompletionHom,
      toRationalLocalizationHom_def]
    rfl
  exact hhom ▸ (inferInstance : IsIso e.hom)

/-- The canonical completion morphism `toCompletionHom` is topologically of finite type. -/
theorem isTopologicallyFiniteType_toCompletionHom :
    (toCompletionHom P hP hsheaf).IsTopologicallyFiniteType :=
  isTopologicallyFiniteType_toRationalLocalizationHom P hP hsheaf (𝟙 _) ({1} : Finset A) 1 (by simp)

/-- When `A` is discrete, the underlying ring homomorphism of `toCompletionHom` is algebraically of
finite presentation (`RingHom.FinitePresentation`). -/
theorem finitePresentation_toCompletionHom [DiscreteTopology A] :
    (toCompletionHom P hP hsheaf).toRingHom.FinitePresentation :=
  finitePresentation_toRationalLocalizationHom P hP hsheaf (𝟙 _) ({1} : Finset A) 1 (by simp)

/-- Huber's standing class ascends from a Huber ring `A` to the completed presentation
`ofCompletion P hP hsheaf`. -/
theorem isHuberStandard_ofCompletion [IsHuberStandard A] :
    IsHuberStandard (ofCompletion P hP hsheaf).Ring :=
  .of_isTopologicallyFiniteType
    (isTopologicallyFiniteType_toCompletionHom P hP hsheaf).isTopologicallyFiniteType_toRingHom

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
  unfold toCompletionHom
  rw [toRationalLocalizationHom_def, toRationalLocalizationHom_def]
  exact P.completionLocPairMap_comp_toCompletionLocHom S hP ({1} : Finset A) 1
    (Localization.Away (1 : A)) (P.hasDenominatorPower_of_isOpen_span _ 1 _ (by simp)) P' T hP' φ
    ({1} : Finset B) 1 (Localization.Away (1 : B))
    (P'.hasDenominatorPower_of_isOpen_span _ 1 _ (by simp)) (map_one φ.toRingHom) (by simp)

/-- **Commuting completion square**: `pairComap` of `ofCompletionMap` intertwines the completion
isomorphisms `(ofCompletion ...).hom` with `presentationLimitPreAdicSpacePairComap`. -/
@[reassoc]
theorem pairComap_ofCompletionMap_comp_hom (φ : Pair.Hom S T) :
    (ofCompletion P hP hsheafA).pairComap (ofCompletion P' hP' hsheafB)
        (ofCompletionMap P hP hsheafA P' hP' hsheafB φ) ≫
      (ofCompletion P hP hsheafA).hom =
      (ofCompletion P' hP' hsheafB).hom ≫
        presentationLimitPreAdicSpacePairComap P P' hP hP' hsheafB φ := by
  rw [ofCompletion_hom, ofCompletion_hom, pairComap,
    ← presentationLimitPreAdicSpacePairComap_comp, ← presentationLimitPreAdicSpacePairComap_comp,
    ofCompletionMap_comp_toCompletionHom]

/-- `ofCompletionMap` sends the identity morphism of `S` to the identity morphism of the completed
pair. -/
@[simp]
theorem ofCompletionMap_id :
    ofCompletionMap P hP hsheafA P hP hsheafA (Pair.Hom.id S) =
      Pair.Hom.id (ofCompletion P hP hsheafA).pair := by
  apply (ofCompletion P hP hsheafA).pairComap_comp_hom_injective (ofCompletion P hP hsheafA)
  dsimp only
  rw [pairComap_ofCompletionMap_comp_hom, presentationLimitPreAdicSpacePairComap_id,
    Category.comp_id, pairComap, presentationLimitPreAdicSpacePairComap_id, Category.id_comp]

/-- `ofCompletionMap` is functorial with respect to composition of Huber-pair morphisms. -/
@[simp]
theorem ofCompletionMap_comp {C : Type u} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C]
    [IsHuberRing C] {U : Pair C} (P'' : PairOfDefinition C) (hU : P''.ringOfDefinition ≤ U.plus)
    (hsheafC : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa U.plus))
      (presentationLimitPresheaf P'' U.plus)) (φ : Pair.Hom S T) (ψ : Pair.Hom T U) :
    (ofCompletionMap P' hP' hsheafB P'' hU hsheafC ψ).comp
        (ofCompletionMap P hP hsheafA P' hP' hsheafB φ) =
      ofCompletionMap P hP hsheafA P'' hU hsheafC (ψ.comp φ) := by
  symm
  apply (ofCompletion P hP hsheafA).pairComap_comp_hom_injective (ofCompletion P'' hU hsheafC)
  dsimp only
  rw [pairComap_ofCompletionMap_comp_hom,
    presentationLimitPreAdicSpacePairComap_comp P P' P'' hP hP' hU hsheafB hsheafC,
    ← Category.assoc, ← pairComap_ofCompletionMap_comp_hom P' hP' hsheafB P'' hU hsheafC ψ,
    Category.assoc, ← pairComap_ofCompletionMap_comp_hom P hP hsheafA P' hP' hsheafB φ,
    ← Category.assoc, pairComap, pairComap, pairComap,
    ← presentationLimitPreAdicSpacePairComap_comp]

/-- `ofCompletionMap` preserves `Pair.Hom.IsTopologicallyFiniteType`. -/
theorem isTopologicallyFiniteType_ofCompletionMap (φ : Pair.Hom S T)
    (hφ : φ.IsTopologicallyFiniteType) :
    (ofCompletionMap P hP hsheafA P' hP' hsheafB φ).IsTopologicallyFiniteType :=
  P.isTopologicallyFiniteType_completionLocPairMap S hP ({1} : Finset A) 1 (Localization.Away 1)
    (P.hasDenominatorPower_of_isOpen_span _ 1 _ (by simp)) P' T hP' φ ({1} : Finset B) 1
    (Localization.Away 1) (P'.hasDenominatorPower_of_isOpen_span _ 1 _ (by simp))
    (map_one φ.toRingHom) (by simp) hφ (by simp)

/-- Under `IsHuberStandard A`, topological finite type of `φ`, the conditional hypothesis that
`φ.toRingHom` is algebraically of finite presentation whenever the original base `A` is discrete
(`DiscreteTopology A → φ.toRingHom.FinitePresentation`), and discrete completed base
`(ofCompletion P hP hsheafA).Ring`, `(ofCompletionMap ... φ).toRingHom` is finitely presented. -/
theorem finitePresentation_ofCompletionMap_of_discreteTopology [IsHuberStandard A]
    (φ : Pair.Hom S T) (hφ : φ.IsTopologicallyFiniteType)
    (hfp : DiscreteTopology A → φ.toRingHom.FinitePresentation)
    [DiscreteTopology (ofCompletion P hP hsheafA).Ring] :
    (ofCompletionMap P hP hsheafA P' hP' hsheafB φ).toRingHom.FinitePresentation :=
  (isTopologicallyFiniteType_toCompletionHom P hP hsheafA).isTopologicallyFiniteType_toRingHom
    |>.finitePresentation_of_comp
      (isTopologicallyFiniteType_ofCompletionMap P hP hsheafA P' hP' hsheafB φ
        hφ).isTopologicallyFiniteType_toRingHom
      fun hDiscA ↦ by
        have : DiscreteTopology B := hφ.isTopologicallyFiniteType_toRingHom.discreteTopology
        rw [← Pair.Hom.toRingHom_comp, ofCompletionMap_comp_toCompletionHom,
          Pair.Hom.toRingHom_comp]
        exact (finitePresentation_toCompletionHom P' hP' hsheafB).comp (hfp hDiscA)

/-- Transfer of topological finite type and conditional algebraic finite presentation along a
chart factorisation `φ.comp ψ = (CX₀.rationalLocalizationHom TC sC hTC).comp χ`. -/
theorem isTopologicallyFiniteType_and_finitePresentation_of_comp_rationalLocalization
    {X₀ Y₀ Z₀ : PreAdicSpace.{u}} {CZ : CompleteAffinoidOpen Z₀} [IsHuberStandard CZ.Ring]
    {CY : CompleteAffinoidOpen Y₀} {CX₀ : CompleteAffinoidOpen X₀} {TC : Finset CX₀.Ring}
    {sC : CX₀.Ring} {hTC : IsOpen (Ideal.span (TC : Set CX₀.Ring) : Set CX₀.Ring)}
    {ψ : Pair.Hom CZ.pair CY.pair} (hψ : ψ.IsTopologicallyFiniteType)
    {χ : Pair.Hom CZ.pair CX₀.pair} (hχ : χ.IsTopologicallyFiniteType)
    (hχ_fp : DiscreteTopology CZ.Ring → χ.toRingHom.FinitePresentation)
    {φ : Pair.Hom CY.pair (CX₀.rationalLocalization TC sC hTC).pair}
    (hcomp : φ.comp ψ = (CX₀.rationalLocalizationHom TC sC hTC).comp χ) :
    φ.IsTopologicallyFiniteType ∧ (DiscreteTopology CY.Ring → φ.toRingHom.FinitePresentation) := by
  have hφ_tft : φ.IsTopologicallyFiniteType :=
    .of_comp (hcomp ▸ (isTopologicallyFiniteType_toRationalLocalizationHom
      CX₀.pairOfDefinition CX₀.le_plus CX₀.isSheaf CX₀.hom TC sC hTC).comp hχ)
  refine ⟨hφ_tft, fun _ ↦ hψ.isTopologicallyFiniteType_toRingHom.finitePresentation_of_comp
    hφ_tft.isTopologicallyFiniteType_toRingHom fun hDiscA ↦ ?_⟩
  have : DiscreteTopology CX₀.Ring := hχ.isTopologicallyFiniteType_toRingHom.discreteTopology
  rw [← Pair.Hom.toRingHom_comp, hcomp, Pair.Hom.toRingHom_comp]
  exact (finitePresentation_toRationalLocalizationHom
    CX₀.pairOfDefinition CX₀.le_plus CX₀.isSheaf CX₀.hom TC sC hTC).comp (hχ_fp hDiscA)

end TauCeti.PreAdicSpace.CompleteAffinoidOpen
