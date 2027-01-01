/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.WeaklyFiniteType
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.PairEquiv
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafForEveryPresentation
public import TauCeti.RingTheory.Huber.Pair.Category

/-!
# Affinoid adic spaces and their morphisms

This file packages the adic spectrum of a sheafy Huber pair as an object of Wedhorn's category
`TauCeti.AdicSpace` (`(Adic)`), both for an explicit compatible pair of definition
(`TauCeti.AdicSpace.ofPresentation`, mirroring `TauCeti.AffinoidPreAdicSpace.ofPresentation`) and
canonically from `TauCeti.Huber.IsSheafyForEveryPresentation` without choosing a pair of definition
(`TauCeti.AdicSpace.ofPair`).

Any two compatible pairs of definition give canonically isomorphic objects of `AdicSpace`
(`TauCeti.AdicSpace.ofPresentationPairChangeIso`, `TauCeti.AdicSpace.ofPairIsoOfPresentation`),
naturally in morphisms of Huber pairs. When the coefficient rings are complete and Hausdorff,
Huber's global-sections correspondence identifies morphisms `Spa(B, B⁺) ⟶ Spa(A, A⁺)` in
`AdicSpace` bijectively with morphisms of Huber pairs `(A, A⁺) → (B, B⁺)`
(`TauCeti.AdicSpace.ofPresentationHomEquiv`, `TauCeti.AdicSpace.ofPairHomEquiv`).

Categorically, `ofPair` and `comapOfPair` form a contravariant functor from sheafy Huber pairs in
`TauCeti.HuberPairCat` to `AdicSpace` (`TauCeti.AdicSpace.spaFunctor`), and Huber's bijection says
that it is fully faithful on complete Hausdorff sheafy Huber pairs
(`TauCeti.AdicSpace.spaFunctorCompleteSeparated.fullyFaithful`).

## Main definitions

* `TauCeti.AdicSpace.ofPresentation`, `TauCeti.AdicSpace.comapOfPresentation`: the affinoid adic
  space and induced morphism attached to explicit compatible pairs of definition.
* `TauCeti.AdicSpace.ofPair`, `TauCeti.AdicSpace.comapOfPair`: the canonical affinoid adic space
  and induced morphism attached to sheafy Huber pairs (`IsSheafyForEveryPresentation`).
* `TauCeti.AdicSpace.ofPairIsoOfPresentation`: the canonical isomorphism comparing `ofPair` with
  `ofPresentation` for any compatible pair of definition.
* `TauCeti.AdicSpace.ofPairHomeomorph`: the canonical homeomorphism
  `(ofPair S hS).obj ≃ₜ spa S.plus` on underlying topological spaces.
* `TauCeti.AdicSpace.ofPresentationHomEquiv`, `TauCeti.AdicSpace.ofPairHomEquiv`: Huber's
  bijection `(Spa(B, B⁺) ⟶ Spa(A, A⁺)) ≃ Pair.Hom S T` for complete Hausdorff Huber pairs.
* `TauCeti.HuberPairCat.isSheafy`: the sheafy Huber pairs, as an `ObjectProperty`.
* `TauCeti.AdicSpace.spaFunctor`: the adic spectrum as a functor from sheafy Huber pairs to
  `AdicSpace`, with functor laws `TauCeti.AdicSpace.comapOfPair_id` and
  `TauCeti.AdicSpace.comapOfPair_comp`.
* `TauCeti.AdicSpace.spaFunctorCompleteSeparated` and
  `TauCeti.AdicSpace.spaFunctorCompleteSeparated.fullyFaithful`: its restriction to complete
  Hausdorff sheafy Huber pairs is fully faithful.

## Main results

* `TauCeti.AdicSpace.ofPair_comp_right_inj` gives cancellation for injective ring maps.
* `TauCeti.AdicSpace.exists_restrict_iso_ofPair`: a complete affinoid open of an adic space is an
  `ofPair` chart on its image.
* `TauCeti.AdicSpace.inv_ofRestrict_comp_eq_comapOfPair` expresses a square of complete
  affinoid opens in these charts.
* `TauCeti.AdicSpace.IsLocallyStablySheafy.exists_ofPair_isOpenImmersion`: every neighbourhood of a
  point of a locally stably sheafy adic space contains a stably sheafy `ofPair` chart around it.
* `TauCeti.AdicSpace.exists_mem_spaBasicOpen_subset_opens`: rational subsets form a basis of the
  topology of `ofPair S hS`.
* `TauCeti.AdicSpace.isAnalytic_ofPair_iff` and `TauCeti.AdicSpace.IsAnalytic.ofPair`: analyticity
  criterion for `ofPair` and automatic analyticity over Tate rings.
* `TauCeti.AdicSpace.isOpenImmersion_comapOfPair_toCompletionLocHom` and
  `TauCeti.AdicSpace.range_comapOfPair_toCompletionLocHom`: rational localization induces an open
  immersion on `ofPair` with image the corresponding rational subset.
* `TauCeti.AdicSpace.isHomeomorph_comapOfPair_quotientHom_base` and
  `TauCeti.AdicSpace.isHomeomorph_comapOfPair_quotientHom_base_of_isNilpotent`: quotienting a sheafy
  Huber pair by a locally nilpotent or nilpotent ideal induces a homeomorphism on underlying adic
  spectra.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217
  (1994), §2, Proposition 2.1(i).
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.1–§8.2, Proposition 8.19 and
  Definition 8.22.
-/

public section

open CategoryTheory TopologicalSpace

namespace TauCeti.AdicSpace

open Huber PreAdicSpace ValuationSpectrum

universe u

section OfPresentation

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  {C : Type u} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]

/-- The affinoid adic space `Spa(A, A⁺)` attached to a Huber pair `S`, a compatible pair of
definition `P`, and a proof that its presentation-limit structure presheaf is a sheaf.

This is reducible so that `(ofPresentation S P hP hsheaf).obj` reduces to
`presentationLimitPreAdicSpace` when typing morphisms in the full subcategory `AdicSpace`. -/
noncomputable abbrev ofPresentation (S : Pair A) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus)) : AdicSpace.{u} :=
  ⟨presentationLimitPreAdicSpace P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hP,
    isAdic_presentationLimitPreAdicSpace P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP hsheaf⟩

/-- The underlying pre-adic space of `AdicSpace.ofPresentation` is
`presentationLimitPreAdicSpace`. -/
theorem ofPresentation_obj (S : Pair A) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus)) :
    (ofPresentation S P hP hsheaf).obj =
      presentationLimitPreAdicSpace P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hP :=
  (rfl)

/-- Every `AdicSpace.ofPresentation` is an affinoid pre-adic space. -/
theorem isAffinoid_ofPresentation (S : Pair A) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus)) :
    isAffinoid (ofPresentation S P hP hsheaf).obj :=
  isAffinoid_presentationLimitPreAdicSpace S P hP

/-- The morphism `Spa(B, B⁺) ⟶ Spa(A, A⁺)` in `AdicSpace` induced contravariantly by a morphism of
Huber pairs `φ : (A, A⁺) → (B, B⁺)` for explicit compatible pairs of definition. -/
noncomputable def comapOfPresentation (S : Pair A) (P : PairOfDefinition A)
    (hS : P.ringOfDefinition ≤ S.plus)
    (hsheafS : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (T : Pair B) (P' : PairOfDefinition B) (hT : P'.ringOfDefinition ≤ T.plus)
    (hsheafT : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
      (presentationLimitPresheaf P' T.plus))
    (φ : Pair.Hom S T) :
    ofPresentation T P' hT hsheafT ⟶ ofPresentation S P hS hsheafS :=
  ObjectProperty.homMk (presentationLimitPreAdicSpacePairComap P P' hS hT hsheafT φ)

@[simp]
theorem comapOfPresentation_hom (S : Pair A) (P : PairOfDefinition A)
    (hS : P.ringOfDefinition ≤ S.plus)
    (hsheafS : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (T : Pair B) (P' : PairOfDefinition B) (hT : P'.ringOfDefinition ≤ T.plus)
    (hsheafT : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
      (presentationLimitPresheaf P' T.plus))
    (φ : Pair.Hom S T) :
    (comapOfPresentation S P hS hsheafS T P' hT hsheafT φ).hom =
      presentationLimitPreAdicSpacePairComap P P' hS hT hsheafT φ :=
  (rfl)

/-- On points, `comapOfPresentation` acts by `Pair.Hom.spaComap`. -/
theorem comapOfPresentation_base_apply (S : Pair A) (P : PairOfDefinition A)
    (hS : P.ringOfDefinition ≤ S.plus)
    (hsheafS : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (T : Pair B) (P' : PairOfDefinition B) (hT : P'.ringOfDefinition ≤ T.plus)
    (hsheafT : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
      (presentationLimitPresheaf P' T.plus))
    (φ : Pair.Hom S T) (x : (ofPresentation T P' hT hsheafT).obj) :
    ((comapOfPresentation S P hS hsheafS T P' hT hsheafT φ).hom.base x : spa S.plus) =
      φ.spaComap x :=
  presentationLimitPreAdicSpacePairComap_base_apply P P' hS hT hsheafT φ x

@[simp]
theorem comapOfPresentation_id (S : Pair A) (P : PairOfDefinition A)
    (hS : P.ringOfDefinition ≤ S.plus)
    (hsheafS : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus)) :
    comapOfPresentation S P hS hsheafS S P hS hsheafS (Pair.Hom.id S) =
      𝟙 (ofPresentation S P hS hsheafS) := by
  ext1
  exact presentationLimitPreAdicSpacePairComap_id P hS hsheafS

/-- Contravariant functoriality of `comapOfPresentation`. -/
@[reassoc]
theorem comapOfPresentation_comp (S : Pair A) (P : PairOfDefinition A)
    (hS : P.ringOfDefinition ≤ S.plus)
    (hsheafS : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (T : Pair B) (P' : PairOfDefinition B) (hT : P'.ringOfDefinition ≤ T.plus)
    (hsheafT : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
      (presentationLimitPresheaf P' T.plus))
    (U : Pair C) (P'' : PairOfDefinition C) (hU : P''.ringOfDefinition ≤ U.plus)
    (hsheafU : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa U.plus))
      (presentationLimitPresheaf P'' U.plus))
    (φ : Pair.Hom S T) (ψ : Pair.Hom T U) :
    comapOfPresentation S P hS hsheafS U P'' hU hsheafU (ψ.comp φ) =
      comapOfPresentation T P' hT hsheafT U P'' hU hsheafU ψ ≫
        comapOfPresentation S P hS hsheafS T P' hT hsheafT φ := by
  ext1
  exact presentationLimitPreAdicSpacePairComap_comp P P' P'' hS hT hU hsheafT hsheafU φ ψ

/-- Canonical isomorphism in `AdicSpace` between the affinoid objects constructed from any two
compatible pairs of definition of `(A, A⁺)`. -/
noncomputable def ofPresentationPairChangeIso (S : Pair A) (P P' : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus) (hP' : P'.ringOfDefinition ≤ S.plus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (hsheaf' : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P' S.plus)) :
    ofPresentation S P hP hsheaf ≅ ofPresentation S P' hP' hsheaf' :=
  ObjectProperty.isoMk _ (presentationLimitPreAdicSpacePairChangeIso P P' hP hP' hsheaf hsheaf')

@[simp]
theorem ofPresentationPairChangeIso_hom (S : Pair A) (P P' : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus) (hP' : P'.ringOfDefinition ≤ S.plus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (hsheaf' : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P' S.plus)) :
    (ofPresentationPairChangeIso S P P' hP hP' hsheaf hsheaf').hom =
      comapOfPresentation S P' hP' hsheaf' S P hP hsheaf (Pair.Hom.id S) := by
  ext1
  exact presentationLimitPreAdicSpacePairChangeIso_hom P P' hP hP' hsheaf hsheaf'

@[simp]
theorem ofPresentationPairChangeIso_inv (S : Pair A) (P P' : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus) (hP' : P'.ringOfDefinition ≤ S.plus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (hsheaf' : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P' S.plus)) :
    (ofPresentationPairChangeIso S P P' hP hP' hsheaf hsheaf').inv =
      comapOfPresentation S P hP hsheaf S P' hP' hsheaf' (Pair.Hom.id S) := by
  ext1
  exact presentationLimitPreAdicSpacePairChangeIso_inv P P' hP hP' hsheaf hsheaf'

/-- `comapOfPresentation` unfolds to `ObjectProperty.homMk` applied to
`presentationLimitPreAdicSpaceComap`. -/
theorem comapOfPresentation_eq_homMk_presentationLimitPreAdicSpaceComap
    (S : Pair A) (P : PairOfDefinition A) (hS : P.ringOfDefinition ≤ S.plus)
    (hsheafS : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (T : Pair B) (P' : PairOfDefinition B) (hT : P'.ringOfDefinition ≤ T.plus)
    (hsheafT : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
      (presentationLimitPresheaf P' T.plus))
    (φ : Pair.Hom S T) :
    comapOfPresentation S P hS hsheafS T P' hT hsheafT φ =
      ObjectProperty.homMk (presentationLimitPreAdicSpaceComap φ.toRingHom φ.continuous_toRingHom
        φ.map_mem_plus S.isRingOfIntegralElements.isPowerBounded_of_mem
        T.isRingOfIntegralElements.isPowerBounded_of_mem hS hT hsheafT) := by
  ext1
  exact presentationLimitPreAdicSpacePairComap_def P P' hS hT hsheafT φ

/-- For complete Hausdorff `B`, `comapOfPresentation` is adic if and only if the underlying ring
homomorphism is adic. -/
theorem isAdic_comapOfPresentation_iff {B : Type u} [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [CompleteSpace B] [T0Space B] [IsHuberRing B]
    (S : Pair A) (P : PairOfDefinition A) (hS : P.ringOfDefinition ≤ S.plus)
    (hsheafS : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (T : Pair B) (P' : PairOfDefinition B) (hT : P'.ringOfDefinition ≤ T.plus)
    (hsheafT : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
      (presentationLimitPresheaf P' T.plus))
    (φ : Pair.Hom S T) :
    IsAdic (comapOfPresentation S P hS hsheafS T P' hT hsheafT φ) ↔ IsAdicHom φ.toRingHom := by
  rw [comapOfPresentation_eq_homMk_presentationLimitPreAdicSpaceComap]
  exact IsAdic.iff_isAdicHom P P' hS hT hsheafT (ofPresentation S P hS hsheafS).property φ

/-- For complete Hausdorff `B`, `comapOfPresentation` is locally of weakly finite type whenever the
underlying ring homomorphism is topologically of finite type. -/
theorem locallyOfWeaklyFiniteType_comapOfPresentation {B : Type u} [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [CompleteSpace B] [T0Space B] [IsHuberRing B]
    (S : Pair A) (P : PairOfDefinition A) (hS : P.ringOfDefinition ≤ S.plus)
    (hsheafS : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (T : Pair B) (P' : PairOfDefinition B) (hT : P'.ringOfDefinition ≤ T.plus)
    (hsheafT : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
      (presentationLimitPresheaf P' T.plus))
    (φ : Pair.Hom S T) (hφ : IsTopologicallyFiniteType φ.toRingHom) :
    LocallyOfWeaklyFiniteType (comapOfPresentation S P hS hsheafS T P' hT hsheafT φ) := by
  rw [comapOfPresentation_eq_homMk_presentationLimitPreAdicSpaceComap]
  exact locallyOfWeaklyFiniteType_presentationLimitPreAdicSpaceComap P P' hS hT hsheafT
    (ofPresentation S P hS hsheafS).property φ hφ

end OfPresentation

section OfPresentationComplete

variable {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [CompleteSpace A] [T0Space A] [IsHuberRing A]
  {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B] [IsHuberRing B]

/-- **Huber's bijection in `AdicSpace` for explicit presentations**: morphisms
`Spa(B, B⁺) ⟶ Spa(A, A⁺)` in `AdicSpace` between complete Hausdorff affinoid adic spaces correspond
bijectively to morphisms of Huber pairs `(A, A⁺) → (B, B⁺)`. -/
noncomputable def ofPresentationHomEquiv (S : Pair A) (P : PairOfDefinition A)
    (hS : P.ringOfDefinition ≤ S.plus)
    (hsheafS : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (T : Pair B) (P' : PairOfDefinition B) (hT : P'.ringOfDefinition ≤ T.plus)
    (hsheafT : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
      (presentationLimitPresheaf P' T.plus)) :
    (ofPresentation T P' hT hsheafT ⟶ ofPresentation S P hS hsheafS) ≃ Pair.Hom S T :=
  (ObjectProperty.fullyFaithfulι isAdic).homEquiv.trans
    (presentationLimitPreAdicSpaceHomEquiv P P' S T hS hT hsheafT)

@[simp]
theorem ofPresentationHomEquiv_apply (S : Pair A) (P : PairOfDefinition A)
    (hS : P.ringOfDefinition ≤ S.plus)
    (hsheafS : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (T : Pair B) (P' : PairOfDefinition B) (hT : P'.ringOfDefinition ≤ T.plus)
    (hsheafT : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
      (presentationLimitPresheaf P' T.plus))
    (f : ofPresentation T P' hT hsheafT ⟶ ofPresentation S P hS hsheafS) :
    ofPresentationHomEquiv S P hS hsheafS T P' hT hsheafT f =
      presentationLimitHomPairHom P P' S T hS hT f.hom := by
  rw [ofPresentationHomEquiv, Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply,
    ObjectProperty.ι_map, presentationLimitPreAdicSpaceHomEquiv_apply]

@[simp]
theorem ofPresentationHomEquiv_symm_apply (S : Pair A) (P : PairOfDefinition A)
    (hS : P.ringOfDefinition ≤ S.plus)
    (hsheafS : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (T : Pair B) (P' : PairOfDefinition B) (hT : P'.ringOfDefinition ≤ T.plus)
    (hsheafT : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
      (presentationLimitPresheaf P' T.plus))
    (φ : Pair.Hom S T) :
    (ofPresentationHomEquiv S P hS hsheafS T P' hT hsheafT).symm φ =
      comapOfPresentation S P hS hsheafS T P' hT hsheafT φ := by
  apply (ofPresentationHomEquiv S P hS hsheafS T P' hT hsheafT).injective
  rw [Equiv.apply_symm_apply, ofPresentationHomEquiv_apply, comapOfPresentation_hom,
    presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap P P' S T hS hT hsheafT]

end OfPresentationComplete

section OfPair

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  {C : Type u} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]

/-- The canonical affinoid adic space `Spa(A, A⁺)` attached to a Huber pair `S` whose plus ring
satisfies `IsSheafyForEveryPresentation`. Up to canonical isomorphism
(`ofPairIsoOfPresentation`), it is independent of any choice of compatible pair of definition. -/
noncomputable def ofPair (S : Pair A) (hS : IsSheafyForEveryPresentation S.plus) :
    AdicSpace.{u} :=
  ofPresentation S hS.exists_compatible_isSheaf.choose
    hS.exists_compatible_isSheaf.choose_spec.1 hS.exists_compatible_isSheaf.choose_spec.2

/-- Every `AdicSpace.ofPair` is an affinoid pre-adic space. -/
theorem isAffinoid_ofPair (S : Pair A) (hS : IsSheafyForEveryPresentation S.plus) :
    isAffinoid (ofPair S hS).obj :=
  isAffinoid_presentationLimitPreAdicSpace S _ _

/-- The underlying topological carrier of `ofPair S hS` is `TopCat.of ↥(spa S.plus)`. -/
theorem ofPair_carrier (S : Pair A) (hS : IsSheafyForEveryPresentation S.plus) :
    ((ofPair S hS).obj.toPresheafedSpace : TopCat) = TopCat.of ↥(spa S.plus) :=
  presentationLimitPreAdicSpace_carrier _ _ _ _

/-- Canonical homeomorphism between the underlying space of `AdicSpace.ofPair S hS` and
`ValuationSpectrum.spa S.plus`. -/
noncomputable def ofPairHomeomorph (S : Pair A) (hS : IsSheafyForEveryPresentation S.plus) :
    (ofPair S hS).obj ≃ₜ spa S.plus :=
  TopCat.homeoOfIso (eqToIso (ofPair_carrier S hS))

/-- The morphism `Spa(B, B⁺) ⟶ Spa(A, A⁺)` in `AdicSpace` induced contravariantly by a morphism of
sheafy Huber pairs `φ : (A, A⁺) → (B, B⁺)`. -/
noncomputable def comapOfPair {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (φ : Pair.Hom S T) :
    ofPair T hT ⟶ ofPair S hS :=
  comapOfPresentation S hS.exists_compatible_isSheaf.choose
    hS.exists_compatible_isSheaf.choose_spec.1 hS.exists_compatible_isSheaf.choose_spec.2
    T hT.exists_compatible_isSheaf.choose
    hT.exists_compatible_isSheaf.choose_spec.1 hT.exists_compatible_isSheaf.choose_spec.2 φ

@[simp]
theorem comapOfPair_id (S : Pair A) (hS : IsSheafyForEveryPresentation S.plus) :
    comapOfPair hS hS (Pair.Hom.id S) = 𝟙 (ofPair S hS) :=
  comapOfPresentation_id _ _ _ _

/-- Contravariant functoriality of `comapOfPair` with respect to `Pair.Hom.comp`. -/
@[reassoc]
theorem comapOfPair_comp {S : Pair A} {T : Pair B} {U : Pair C}
    (hS : IsSheafyForEveryPresentation S.plus)
    (hT : IsSheafyForEveryPresentation T.plus)
    (hU : IsSheafyForEveryPresentation U.plus)
    (φ : Pair.Hom S T) (ψ : Pair.Hom T U) :
    comapOfPair hS hU (ψ.comp φ) = comapOfPair hT hU ψ ≫ comapOfPair hS hT φ :=
  comapOfPresentation_comp _ _ _ _ _ _ _ _ _ _ _ _ φ ψ

end OfPair

/-- The sheafy Huber pairs: those whose plus ring satisfies `IsSheafyForEveryPresentation`, so
that their adic spectrum is an adic space. -/
abbrev _root_.TauCeti.HuberPairCat.isSheafy : ObjectProperty HuberPairCat.{u} :=
  fun X ↦ IsSheafyForEveryPresentation X.pair.plus

/-- **The adic spectrum as a functor**: `Spa` is a contravariant functor from sheafy Huber pairs
to adic spaces, sending `(A, A⁺)` to `ofPair` and a morphism of Huber pairs to `comapOfPair`. Its
functor laws are `comapOfPair_id` and `comapOfPair_comp`. -/
@[expose] noncomputable def spaFunctor :
    HuberPairCat.isSheafy.{u}.FullSubcategoryᵒᵖ ⥤ AdicSpace.{u} where
  obj X := ofPair X.unop.obj.pair X.unop.property
  map f := comapOfPair _ _ f.unop.hom.hom
  map_id _ := by simp
  map_comp {X Y Z} f g := by
    simpa using comapOfPair_comp Z.unop.property Y.unop.property X.unop.property g.unop.hom.hom
      f.unop.hom.hom

/-- `spaFunctor` sends a sheafy Huber pair to `ofPair`. -/
@[simp]
theorem spaFunctor_obj (X : HuberPairCat.isSheafy.{u}.FullSubcategoryᵒᵖ) :
    spaFunctor.obj X = ofPair X.unop.obj.pair X.unop.property :=
  (rfl)

/-- `spaFunctor` sends a morphism of sheafy Huber pairs to `comapOfPair`. -/
@[simp]
theorem spaFunctor_map {X Y : HuberPairCat.isSheafy.{u}.FullSubcategoryᵒᵖ} (f : X ⟶ Y) :
    spaFunctor.map f = comapOfPair _ _ f.unop.hom.hom :=
  (rfl)

section OfPair

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  {C : Type u} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]

/-- On points, `comapOfPair` acts as `Pair.Hom.spaComap` under `ofPairHomeomorph`. -/
@[simp]
theorem ofPairHomeomorph_comapOfPair_apply {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (φ : Pair.Hom S T) (x : (ofPair T hT).obj) :
    ofPairHomeomorph S hS ((comapOfPair hS hT φ).hom.base x) =
      φ.spaComap (ofPairHomeomorph T hT x) := by
  -- `ofPair` is sealed in the public interface because it chooses a pair of definition; once
  -- unfolded, its carrier is definitionally `TopCat.of ↥(spa _.plus)` via the exposed
  -- `presentationLimitPreAdicSpace`, so `eqToIso (ofPair_carrier _ _)` is `eqToIso rfl` and
  -- `TopCat.homeoOfIso` acts as the identity on points.
  dsimp only [ofPair, ofPairHomeomorph, comapOfPair, TopCat.homeoOfIso_apply, eqToIso.hom,
    eqToHom_refl]
  exact comapOfPresentation_base_apply _ _ _ _ _ _ _ _ φ x

/-- Under `ofPairHomeomorph.symm`, the base map of `comapOfPair` transports `Pair.Hom.spaComap`. -/
@[simp]
theorem comapOfPair_base_ofPairHomeomorph_symm {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (φ : Pair.Hom S T) (x : spa T.plus) :
    (comapOfPair hS hT φ).hom.base ((ofPairHomeomorph T hT).symm x) =
      (ofPairHomeomorph S hS).symm (φ.spaComap x) := by
  apply (ofPairHomeomorph S hS).injective
  simp

open scoped Classical in
/-- The preimage of a basic open of `spa S.plus` under `comapOfPair` is the basic open generated by
the mapped elements. -/
theorem comapOfPair_base_preimage_spaBasicOpen {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (φ : Pair.Hom S T) (T' : Finset A) (s : A) :
    (comapOfPair hS hT φ).hom.base ⁻¹'
        (ofPairHomeomorph S hS ⁻¹' (spaBasicOpen S.plus T' s : Set (spa S.plus))) =
      ofPairHomeomorph T hT ⁻¹'
        (spaBasicOpen T.plus (T'.image φ.toRingHom) (φ.toRingHom s) : Set (spa T.plus)) := by
  have hcomp : ⇑(ofPairHomeomorph S hS) ∘ ⇑(comapOfPair hS hT φ).hom.base =
      φ.spaComap ∘ ⇑(ofPairHomeomorph T hT) :=
    funext (ofPairHomeomorph_comapOfPair_apply hS hT φ)
  have hpre : φ.spaComap ⁻¹' (spaBasicOpen S.plus T' s : Set (spa S.plus)) =
      (spaBasicOpen T.plus (T'.image φ.toRingHom) (φ.toRingHom s) : Set (spa T.plus)) :=
    Set.ext fun w ↦
      (Set.mem_preimage.trans mem_spaBasicOpen).trans <|
        (Set.ext_iff.mp (φ.spaComap_preimage_rationalSubset T' s) w).trans mem_spaBasicOpen.symm
  rw [← Set.preimage_comp, hcomp, Set.preimage_comp, hpre]

/-- Every neighbourhood of a point of an affinoid contains a rational subset around the point. -/
theorem exists_mem_spaBasicOpen_subset_opens {S : Pair A} (hS : IsSheafyForEveryPresentation S.plus)
    {O : Opens (ofPair S hS).obj} {x : (ofPair S hS).obj} (hx : x ∈ O) :
    ∃ (F : Finset A) (s : A), IsOpen (Ideal.span (F : Set A) : Set A) ∧
      ofPairHomeomorph S hS x ∈ spaBasicOpen S.plus F s ∧
        ofPairHomeomorph S hS ⁻¹' (spaBasicOpen S.plus F s : Set (spa S.plus)) ⊆ O := by
  obtain ⟨P, -⟩ := hS.exists_compatible_isSheaf
  obtain ⟨⟨F, s, _⟩, hF, hxF, hFO⟩ := exists_presentation_mem_spaBasicOpen_le P
    (U := (Opens.map (TopCat.ofHom ⟨_, (ofPairHomeomorph S hS).symm.continuous⟩)).obj O)
    (x := ofPairHomeomorph S hS x) (Opens.mem_map.mpr (by simpa using hx))
  refine ⟨F, s, hF, hxF, fun y hy ↦ ?_⟩
  have hy' : ofPairHomeomorph S hS y ∈ spaBasicOpen S.plus F s := hy
  simpa using Opens.mem_map.mp (hFO hy')

/-- Canonical isomorphism comparing `ofPair S hS` with `ofPresentation S P hP (hS.isSheaf P hP)`
for any compatible pair of definition `P`. -/
noncomputable def ofPairIsoOfPresentation (S : Pair A) (hS : IsSheafyForEveryPresentation S.plus)
    (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus) :
    ofPair S hS ≅ ofPresentation S P hP (hS.isSheaf P hP) :=
  ofPresentationPairChangeIso S hS.exists_compatible_isSheaf.choose P
    hS.exists_compatible_isSheaf.choose_spec.1 hP
    hS.exists_compatible_isSheaf.choose_spec.2 (hS.isSheaf P hP)

/-- Naturality of `ofPairIsoOfPresentation` relating `comapOfPair` and `comapOfPresentation`. -/
@[reassoc (attr := simp)]
theorem ofPairIsoOfPresentation_hom_comapOfPresentation {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus)
    (P' : PairOfDefinition B) (hP' : P'.ringOfDefinition ≤ T.plus)
    (φ : Pair.Hom S T) :
    (ofPairIsoOfPresentation T hT P' hP').hom ≫
        comapOfPresentation S P hP (hS.isSheaf P hP) T P' hP' (hT.isSheaf P' hP') φ =
      comapOfPair hS hT φ ≫ (ofPairIsoOfPresentation S hS P hP).hom := by
  unfold ofPair comapOfPair ofPairIsoOfPresentation
  rw [ofPresentationPairChangeIso_hom, ofPresentationPairChangeIso_hom,
    ← comapOfPresentation_comp, ← comapOfPresentation_comp, Pair.Hom.comp_id, Pair.Hom.id_comp]

/-- Naturality of `(ofPairIsoOfPresentation _ _ _ _).inv` relating `comapOfPresentation` and
`comapOfPair`. -/
@[reassoc (attr := simp)]
theorem comapOfPresentation_ofPairIsoOfPresentation_inv {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus)
    (P' : PairOfDefinition B) (hP' : P'.ringOfDefinition ≤ T.plus)
    (φ : Pair.Hom S T) :
    comapOfPresentation S P hP (hS.isSheaf P hP) T P' hP' (hT.isSheaf P' hP') φ ≫
        (ofPairIsoOfPresentation S hS P hP).inv =
      (ofPairIsoOfPresentation T hT P' hP').inv ≫ comapOfPair hS hT φ := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact ofPairIsoOfPresentation_hom_comapOfPresentation hS hT P hP P' hP' φ

/-- An isomorphism-invariant morphism property `W` holds for `comapOfPair` if and only if it holds
for `comapOfPresentation` with respect to any compatible pairs of definition `P` and `P'`. -/
theorem comapOfPair_iff_comapOfPresentation (W : MorphismProperty AdicSpace.{u})
    [W.RespectsIso] {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus)
    (P' : PairOfDefinition B) (hP' : P'.ringOfDefinition ≤ T.plus) (φ : Pair.Hom S T) :
    W (comapOfPair hS hT φ) ↔
      W (comapOfPresentation S P hP (hS.isSheaf P hP) T P' hP' (hT.isSheaf P' hP') φ) := by
  rw [← MorphismProperty.cancel_right_of_respectsIso W _ (ofPairIsoOfPresentation S hS P hP).hom,
    ← ofPairIsoOfPresentation_hom_comapOfPresentation hS hT P hP P' hP' φ,
    MorphismProperty.cancel_left_of_respectsIso W]

/-- **Complete affinoid opens as `ofPair` charts.** A complete affinoid open `Spa(B, B⁺) ⟶ X` of an
adic space identifies the open subspace of `X` on its image with `ofPair (B, B⁺)`, compatibly with
the open immersion. -/
theorem exists_restrict_iso_ofPair {X : AdicSpace.{u}} (C : CompleteAffinoidOpen X.obj) :
    ∃ e : X.restrict ⟨Set.range C.hom.base, C.hom.isOpenEmbedding.isOpen_range⟩ ≅
        ofPair C.pair C.isSheafyForEveryPresentation,
      e.inv ≫ X.ofRestrict _ =
        (ofPairIsoOfPresentation C.pair C.isSheafyForEveryPresentation C.pairOfDefinition
          C.le_plus).hom ≫ ObjectProperty.homMk C.hom := by
  refine ⟨(ObjectProperty.isoMk PreAdicSpace.isAdic
    (IsOpenImmersion.isoRestrictOfRangeEq C.hom rfl)).symm ≪≫
      (ofPairIsoOfPresentation C.pair C.isSheafyForEveryPresentation C.pairOfDefinition
        C.le_plus).symm, ?_⟩
  rw [Iso.trans_inv, Iso.symm_inv, Iso.symm_inv, Category.assoc]
  congr 1
  ext1
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.isoMk_hom, ofRestrict_hom,
    ObjectProperty.homMk_hom]
  exact IsOpenImmersion.isoRestrictOfRangeEq_hom_ofRestrict C.hom rfl

/-- A commuting square of complete affinoid opens over `f` gives the corresponding
`comapOfPair` square for any chart isomorphisms as in `exists_restrict_iso_ofPair`. -/
theorem inv_ofRestrict_comp_eq_comapOfPair {X Y : AdicSpace.{u}} {f : X ⟶ Y}
    (CX : CompleteAffinoidOpen X.obj) (CY : CompleteAffinoidOpen Y.obj)
    (φ : Pair.Hom CY.pair CX.pair) (h : CY.pairComap CX φ ≫ CY.hom = CX.hom ≫ f.hom)
    {eX : X.restrict ⟨Set.range CX.hom.base, CX.hom.isOpenEmbedding.isOpen_range⟩ ≅
      ofPair CX.pair CX.isSheafyForEveryPresentation}
    {eY : Y.restrict ⟨Set.range CY.hom.base, CY.hom.isOpenEmbedding.isOpen_range⟩ ≅
      ofPair CY.pair CY.isSheafyForEveryPresentation}
    (hx : eX.inv ≫ X.ofRestrict _ =
      (ofPairIsoOfPresentation CX.pair CX.isSheafyForEveryPresentation CX.pairOfDefinition
        CX.le_plus).hom ≫ ObjectProperty.homMk CX.hom)
    (hy : eY.inv ≫ Y.ofRestrict _ =
      (ofPairIsoOfPresentation CY.pair CY.isSheafyForEveryPresentation CY.pairOfDefinition
        CY.le_plus).hom ≫ ObjectProperty.homMk CY.hom) :
    eX.inv ≫ X.ofRestrict _ ≫ f =
      comapOfPair CY.isSheafyForEveryPresentation CX.isSheafyForEveryPresentation φ ≫
        eY.inv ≫ Y.ofRestrict _ := by
  rw [reassoc_of% hx, hy, ← ofPairIsoOfPresentation_hom_comapOfPresentation_assoc
    CY.isSheafyForEveryPresentation CX.isSheafyForEveryPresentation
    CY.pairOfDefinition CY.le_plus CX.pairOfDefinition CX.le_plus φ]
  congr 1
  ext1
  simpa only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
    comapOfPresentation_hom] using h.symm

/-- For complete Hausdorff `B`, `comapOfPair` is adic if and only if the underlying ring
homomorphism is adic. -/
theorem isAdic_comapOfPair_iff {B : Type u} [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [CompleteSpace B] [T0Space B] [IsHuberRing B]
    {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (φ : Pair.Hom S T) :
    IsAdic (comapOfPair hS hT φ) ↔ IsAdicHom φ.toRingHom :=
  isAdic_comapOfPresentation_iff S _ _ hS.exists_compatible_isSheaf.choose_spec.2
    T _ _ hT.exists_compatible_isSheaf.choose_spec.2 φ

/-- For complete Hausdorff `B`, `comapOfPair` is locally of weakly finite type whenever the
underlying ring homomorphism is topologically of finite type. -/
theorem locallyOfWeaklyFiniteType_comapOfPair {B : Type u} [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [CompleteSpace B] [T0Space B] [IsHuberRing B]
    {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (φ : Pair.Hom S T) (hφ : IsTopologicallyFiniteType φ.toRingHom) :
    LocallyOfWeaklyFiniteType (comapOfPair hS hT φ) :=
  locallyOfWeaklyFiniteType_comapOfPresentation S _ _ hS.exists_compatible_isSheaf.choose_spec.2
    T _ _ hT.exists_compatible_isSheaf.choose_spec.2 φ hφ

/-- `AdicSpace.ofPair T hT` is locally stably sheafy when its coefficient ring is stably
sheafy. -/
theorem isLocallyStablySheafy_ofPair {B : Type u} [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [IsHuberRing B] {T : Pair B}
    (hT : IsSheafyForEveryPresentation T.plus) (hB : IsStablySheafyRing.{u, u} B) :
    (ofPair T hT).IsLocallyStablySheafy :=
  IsLocallyStablySheafy.spa hB T _ hT.exists_compatible_isSheaf.choose_spec.1

/-- **Stably sheafy affinoid neighbourhoods as open immersions.** Every neighbourhood `U` of a point
`y` of a locally stably sheafy adic space contains the image of an open immersion from `Spa(C, C⁺)`
through `y`, for a complete Hausdorff Huber pair `(C, C⁺)` with `C` stably sheafy. -/
theorem IsLocallyStablySheafy.exists_ofPair_isOpenImmersion {Y : AdicSpace.{u}}
    (hY : Y.IsLocallyStablySheafy) {y : Y.obj} {U : Opens Y.obj} (hy : y ∈ U) :
    ∃ (C : Type u) (_ : CommRing C) (_ : UniformSpace C) (_ : IsUniformAddGroup C)
      (_ : IsTopologicalRing C) (_ : CompleteSpace C) (_ : T2Space C) (_ : IsHuberRing C)
      (_ : IsStablySheafyRing.{u, u} C) (R : Pair C) (hR : IsSheafyForEveryPresentation R.plus)
      (i : ofPair R hR ⟶ Y), PreAdicSpace.IsOpenImmersion i.hom ∧
        y ∈ Set.range i.hom.base ∧ Set.range i.hom.base ⊆ U := by
  obtain ⟨W, hW, hyW, hWU⟩ := Opens.isBasis_iff_nbhd.mp hY.isBasis_stablySheafyAffinoidOpens hy
  obtain ⟨C, _, _, _, _, _, _, _, hC, R, P, hP, ⟨e₀⟩⟩ :=
    (isStablySheafyAffinoid_iff _).mp ((mem_propOpens_iff _).mp hW)
  have hR := hC.isSheafyRing.isSheafyForEveryPresentation R.isRingOfIntegralElements
  let e : ofPair R hR ≅ Y.restrict W :=
    ofPairIsoOfPresentation R hR P hP ≪≫ (ObjectProperty.isoMk PreAdicSpace.isAdic e₀).symm
  have hrange : Set.range (e.hom ≫ Y.ofRestrict W).hom.base = W :=
    range_comp_ofRestrict_of_isIso e.hom
  exact ⟨C, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hC, R, hR, e.hom ≫ Y.ofRestrict W, inferInstance,
    hrange.symm.subset hyW, hrange.trans_subset hWU⟩

/-- **`AdicSpace.ofPair S hS` is analytic if and only if `spaAnalytic S.plus = spa S.plus`.** -/
theorem isAnalytic_ofPair_iff (S : Pair A) (hS : IsSheafyForEveryPresentation S.plus) :
    (ofPair S hS).IsAnalytic ↔ spaAnalytic S.plus = spa S.plus :=
  isAnalytic_spa_iff _ S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem _
    hS.exists_compatible_isSheaf.choose_spec.2

/-- **`AdicSpace.ofPair S hS` is analytic whenever `A` is a Tate ring.** -/
theorem IsAnalytic.ofPair {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsTateRing A] (S : Pair A) (hS : IsSheafyForEveryPresentation S.plus) :
    (ofPair S hS).IsAnalytic :=
  IsAnalytic.spa _ S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem _
    hS.exists_compatible_isSheaf.choose_spec.2

/-- **Quotienting a Huber pair by an ideal of nilpotent elements induces a homeomorphism on
underlying adic spectra.** -/
theorem isHomeomorph_comapOfPair_quotientHom_base (S : Pair A)
    (hS : IsSheafyForEveryPresentation S.plus) (J : Ideal A)
    (hSJ : IsSheafyForEveryPresentation (S.quotient J).plus) (hJ : ∀ a ∈ J, IsNilpotent a) :
    IsHomeomorph (comapOfPair hS hSJ (Pair.quotientHom S J)).hom.base := by
  have hsurj : Function.Surjective (Pair.quotientHom S J).spaComap := by
    rw [← Set.range_eq_univ, Pair.Hom.range_spaComap_quotientHom, Set.eq_univ_iff_forall]
    intro v a ha; obtain ⟨n, hn⟩ := hJ a ha
    exact (inferInstance : v.val.supp.IsPrime).mem_of_pow_mem n (hn ▸ v.val.supp.zero_mem)
  have hspa : IsHomeomorph (Pair.quotientHom S J).spaComap :=
    isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨(Pair.Hom.isClosedEmbedding_spaComap_quotientHom S J).isEmbedding, hsurj⟩
  have heq : ⇑(comapOfPair hS hSJ (Pair.quotientHom S J)).hom.base =
      ⇑(ofPairHomeomorph S hS).symm ∘ (Pair.quotientHom S J).spaComap ∘
        ⇑(ofPairHomeomorph (S.quotient J) hSJ) :=
    funext fun _ ↦ (ofPairHomeomorph S hS).injective (by simp)
  exact heq ▸ (ofPairHomeomorph S hS).symm.isHomeomorph.comp
    (hspa.comp (ofPairHomeomorph (S.quotient J) hSJ).isHomeomorph)

/-- **Quotienting a Huber pair by a nilpotent ideal induces a homeomorphism on underlying adic
spectra.** -/
theorem isHomeomorph_comapOfPair_quotientHom_base_of_isNilpotent (S : Pair A)
    (hS : IsSheafyForEveryPresentation S.plus) (J : Ideal A)
    (hSJ : IsSheafyForEveryPresentation (S.quotient J).plus) (hJ : IsNilpotent J) :
    IsHomeomorph (comapOfPair hS hSJ (Pair.quotientHom S J)).hom.base :=
  isHomeomorph_comapOfPair_quotientHom_base S hS J hSJ fun _ ha ↦
    let ⟨n, hn⟩ := hJ
    ⟨n, by have h := Ideal.pow_mem_pow ha n; rwa [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at h⟩

/-- **The structure morphism of a rational localization induces an open immersion on `ofPair`**:
the morphism `comapOfPair hS hSloc (P.toCompletionLocHom S hP F s L hden)` is an open immersion
when `F` spans an open ideal. -/
theorem isOpenImmersion_comapOfPair_toCompletionLocHom (P : PairOfDefinition A) (S : Pair A)
    (hP : P.ringOfDefinition ≤ S.plus) (F : Finset A) (s : A) (L : Type u) [CommRing L]
    [Algebra A L] [IsLocalization.Away s L] (hden : P.HasDenominatorPower F s L)
    (hF : IsOpen (Ideal.span (F : Set A) : Set A)) (hS : IsSheafyForEveryPresentation S.plus) :
    letI := P.locUniformSpace F s L hden
    haveI := P.isUniformAddGroup_locUniformSpace F s L hden
    haveI := P.isTopologicalRing_locUniformSpace F s L hden
    haveI := P.isHuberRing_completion_locTopology F s L hden
    ∀ (hSloc : IsSheafyForEveryPresentation (P.rationalLocalizationPair S hP F s L hden).plus),
      PreAdicSpace.IsOpenImmersion
        (comapOfPair hS hSloc (P.toCompletionLocHom S hP F s L hden)).hom := by
  let _ := P.locUniformSpace F s L hden
  have _ := P.isUniformAddGroup_locUniformSpace F s L hden
  have _ := P.isTopologicalRing_locUniformSpace F s L hden
  have _ := P.isHuberRing_completion_locTopology F s L hden
  intro hSloc
  let Sloc := P.rationalLocalizationPair S hP F s L hden
  let Ploc := P.completionLocalization F s L hden
  have hPloc := P.completionLocalization_ringOfDefinition_le_rationalLocalizationPair S hP F s L
    hden
  let φ := P.toCompletionLocHom S hP F s L hden
  have _ : PreAdicSpace.IsOpenImmersion
      (comapOfPresentation S P hP (hS.isSheaf P hP) Sloc Ploc hPloc (hSloc.isSheaf Ploc hPloc)
        φ).hom := by
    rw [comapOfPresentation_eq_homMk_presentationLimitPreAdicSpaceComap]
    exact isOpenImmersion_presentationLimitPreAdicSpaceComap_toCompletionLocHom P hP F s L hden
      hF (hSloc.isSheaf Ploc hPloc)
  rw [(Iso.eq_comp_inv _).mpr
    (ofPairIsoOfPresentation_hom_comapOfPresentation hS hSloc P hP Ploc hPloc φ).symm]
  infer_instance

/-- **The image of `comapOfPair` along a rational localization is the rational subset
`spaBasicOpen S.plus F s`**, transported along `ofPairHomeomorph S hS`. -/
theorem range_comapOfPair_toCompletionLocHom (P : PairOfDefinition A) (S : Pair A)
    (hP : P.ringOfDefinition ≤ S.plus) (F : Finset A) (s : A) (L : Type u) [CommRing L]
    [Algebra A L] [IsLocalization.Away s L] (hden : P.HasDenominatorPower F s L)
    (hS : IsSheafyForEveryPresentation S.plus) :
    letI := P.locUniformSpace F s L hden
    haveI := P.isUniformAddGroup_locUniformSpace F s L hden
    haveI := P.isTopologicalRing_locUniformSpace F s L hden
    haveI := P.isHuberRing_completion_locTopology F s L hden
    ∀ (hSloc : IsSheafyForEveryPresentation (P.rationalLocalizationPair S hP F s L hden).plus),
      Set.range (comapOfPair hS hSloc (P.toCompletionLocHom S hP F s L hden)).hom.base =
        ofPairHomeomorph S hS ⁻¹' (spaBasicOpen S.plus F s : Set (spa S.plus)) := by
  let _ := P.locUniformSpace F s L hden
  have _ := P.isUniformAddGroup_locUniformSpace F s L hden
  have _ := P.isTopologicalRing_locUniformSpace F s L hden
  have _ := P.isHuberRing_completion_locTopology F s L hden
  intro hSloc
  let Ploc := P.completionLocalization F s L hden
  have hPloc := P.completionLocalization_ringOfDefinition_le_rationalLocalizationPair S hP F s L
    hden
  let φ := P.toCompletionLocHom S hP F s L hden
  have hspa_range : Set.range φ.spaComap = (spaBasicOpen S.plus F s : Set (spa S.plus)) := by
    rw [← range_presentationLimitPreAdicSpaceComap_toCompletionLocHom_base P hP F s L hden
      (hSloc.isSheaf Ploc hPloc), ← presentationLimitPreAdicSpacePairComap_def P Ploc hP hPloc
      (hSloc.isSheaf Ploc hPloc) φ]
    exact (congrArg Set.range (funext (presentationLimitPreAdicSpacePairComap_base_apply
      P Ploc hP hPloc (hSloc.isSheaf Ploc hPloc) φ))).symm
  ext x; rw [Set.mem_preimage, ← hspa_range]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨ofPairHomeomorph _ hSloc y, by simp [← hy, φ]⟩,
    fun ⟨y, hy⟩ ↦ ⟨(ofPairHomeomorph _ hSloc).symm y,
      (ofPairHomeomorph S hS).injective (by simp [hy, φ])⟩⟩

end OfPair

section OfPairComplete

variable {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [CompleteSpace A] [T0Space A] [IsHuberRing A]
  {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B] [IsHuberRing B]
  {C : Type u} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
  [IsTopologicalRing C] [CompleteSpace C] [T0Space C] [IsHuberRing C]

/-- **Huber's bijection in `AdicSpace`**: morphisms `Spa(B, B⁺) ⟶ Spa(A, A⁺)` in `AdicSpace`
between complete Hausdorff sheafy Huber pairs correspond bijectively to morphisms of Huber pairs
`(A, A⁺) → (B, B⁺)`. -/
noncomputable def ofPairHomEquiv {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus) :
    (ofPair T hT ⟶ ofPair S hS) ≃ Pair.Hom S T :=
  ofPresentationHomEquiv S hS.exists_compatible_isSheaf.choose
    hS.exists_compatible_isSheaf.choose_spec.1 hS.exists_compatible_isSheaf.choose_spec.2
    T hT.exists_compatible_isSheaf.choose
    hT.exists_compatible_isSheaf.choose_spec.1 hT.exists_compatible_isSheaf.choose_spec.2

@[simp]
theorem ofPairHomEquiv_symm_apply {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (φ : Pair.Hom S T) :
    (ofPairHomEquiv hS hT).symm φ = comapOfPair hS hT φ :=
  ofPresentationHomEquiv_symm_apply _ _ _ _ _ _ _ _ φ

@[simp]
theorem ofPairHomEquiv_comapOfPair {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (φ : Pair.Hom S T) :
    ofPairHomEquiv hS hT (comapOfPair hS hT φ) = φ := by
  rw [← ofPairHomEquiv_symm_apply hS hT φ, Equiv.apply_symm_apply]

@[simp]
theorem comapOfPair_ofPairHomEquiv {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (f : ofPair T hT ⟶ ofPair S hS) :
    comapOfPair hS hT (ofPairHomEquiv hS hT f) = f := by
  rw [← ofPairHomEquiv_symm_apply hS hT, Equiv.symm_apply_apply]

@[simp]
theorem ofPairHomEquiv_id (S : Pair A) (hS : IsSheafyForEveryPresentation S.plus) :
    ofPairHomEquiv hS hS (𝟙 (ofPair S hS)) = Pair.Hom.id S := by
  rw [← comapOfPair_id S hS, ofPairHomEquiv_comapOfPair]

@[simp]
theorem ofPairHomEquiv_comp {S : Pair A} {T : Pair B} {U : Pair C}
    (hS : IsSheafyForEveryPresentation S.plus)
    (hT : IsSheafyForEveryPresentation T.plus)
    (hU : IsSheafyForEveryPresentation U.plus)
    (f : ofPair U hU ⟶ ofPair T hT) (g : ofPair T hT ⟶ ofPair S hS) :
    ofPairHomEquiv hS hU (f ≫ g) =
      (ofPairHomEquiv hT hU f).comp (ofPairHomEquiv hS hT g) := by
  refine (ofPairHomEquiv hS hU).symm.injective ?_
  rw [Equiv.symm_apply_apply, ofPairHomEquiv_symm_apply, comapOfPair_comp hS hT hU,
    comapOfPair_ofPairHomEquiv, comapOfPair_ofPairHomEquiv]

/-- A morphism of complete affinoids whose ring map is injective detects equality of
morphisms to a complete affinoid. -/
theorem ofPair_comp_right_inj {S : Pair A} {T : Pair B} {U : Pair C}
    {hS : IsSheafyForEveryPresentation S.plus}
    {hT : IsSheafyForEveryPresentation T.plus}
    {hU : IsSheafyForEveryPresentation U.plus}
    (v : ofPair U hU ⟶ ofPair T hT) (hv : Function.Injective (ofPairHomEquiv hT hU v).toRingHom)
    {f g : ofPair T hT ⟶ ofPair S hS} : v ≫ f = v ≫ g ↔ f = g := by
  refine ⟨fun h ↦ ?_, congrArg (v ≫ ·)⟩
  apply (ofPairHomEquiv _ _).injective
  apply Pair.Hom.ext
  apply (RingHom.cancel_left hv).mp
  simpa only [ofPairHomEquiv_comp, Pair.Hom.toRingHom_comp] using
    congrArg (fun m ↦ (ofPairHomEquiv hS hU m).toRingHom) h

end OfPairComplete

/-- `spaFunctor` restricted to the Huber pairs which are complete, Hausdorff and sheafy. -/
noncomputable abbrev spaFunctorCompleteSeparated :
    (HuberPairCat.isCompleteSeparated.{u} ⊓ HuberPairCat.isSheafy).FullSubcategoryᵒᵖ ⥤
      AdicSpace.{u} :=
  (ObjectProperty.ιOfLE inf_le_right).op ⋙ spaFunctor

/-- `spaFunctorCompleteSeparated` sends a morphism of Huber pairs to `comapOfPair`. Not `@[simp]`:
`spaFunctor_map` and the functor composition lemmas already prove it. -/
theorem spaFunctorCompleteSeparated_map
    {X Y : (HuberPairCat.isCompleteSeparated.{u} ⊓ HuberPairCat.isSheafy).FullSubcategoryᵒᵖ}
    (f : X ⟶ Y) :
    spaFunctorCompleteSeparated.map f = comapOfPair _ _ f.unop.hom.hom :=
  (rfl)

section CompleteSeparated

open scoped HuberPairCat

/-- The ring of a complete Hausdorff sheafy Huber pair is complete, as `ofPairHomEquiv` asks. -/
private theorem completeSpace_obj
    (X : (HuberPairCat.isCompleteSeparated.{u} ⊓ HuberPairCat.isSheafy).FullSubcategory) :
    CompleteSpace X.obj :=
  HuberPairCat.completeSpace_of_isCompleteSeparated X.property.1

/-- The ring of a complete Hausdorff sheafy Huber pair is separated, as `ofPairHomEquiv` asks. -/
private theorem t0Space_obj
    (X : (HuberPairCat.isCompleteSeparated.{u} ⊓ HuberPairCat.isSheafy).FullSubcategory) :
    T0Space X.obj :=
  HuberPairCat.t0Space_of_isCompleteSeparated X.property.1

attribute [local instance] completeSpace_obj t0Space_obj

/-- **Huber's theorem, categorically**: on complete Hausdorff sheafy Huber pairs, the adic
spectrum functor is fully faithful, with preimage `ofPairHomEquiv`. -/
noncomputable def spaFunctorCompleteSeparated.fullyFaithful :
    spaFunctorCompleteSeparated.{u}.FullyFaithful where
  preimage {X Y} f := (ObjectProperty.homMk (ConcreteCategory.ofHom (C := HuberPairCat)
    (ofPairHomEquiv Y.unop.property.2 X.unop.property.2 f))).op
  -- `spaFunctorCompleteSeparated_map` rewrites the map; `f` keeps its type
  -- `spaFunctorCompleteSeparated.obj X ⟶ _`, which is `ofPair _ _ ⟶ _` by `spaFunctor_obj`
  -- (`rfl`), so the round trip applies to it as it stands.
  map_preimage {X Y} f := by
    rw [spaFunctorCompleteSeparated_map]
    exact comapOfPair_ofPairHomEquiv Y.unop.property.2 X.unop.property.2 f
  preimage_map f := by
    refine Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (HuberPairCat.hom_ext ?_))
    simp

end CompleteSeparated

end TauCeti.AdicSpace
