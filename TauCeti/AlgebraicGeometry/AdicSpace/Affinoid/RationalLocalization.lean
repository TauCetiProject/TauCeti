/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic
public import TauCeti.RingTheory.Huber.TensorProduct.Pushout
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.BaseChange

/-!
# Base change of a sheafy Huber pair along a rational localization

Let `f : (A, A⁺) → (B, B⁺)` be a morphism of Huber pairs and `(A, A⁺) → (A⟨T/s⟩, A⟨T/s⟩⁺)` a
rational localization, and suppose that the images of `T` generate an open ideal of `B`. If
`(B, B⁺)` is sheafy, then so is every complete Hausdorff pushout `(E, E⁺)` of the two
(`TauCeti.Huber.IsCompletedPushout.isSheafyForEveryPresentation_of_rationalLocalizationPair`), with
no condition of stable sheafiness on `B` or on `A⟨T/s⟩`. The proof compares `(E, E⁺)` with the
rational localization of `(B, B⁺)` at the images of `T` and `s`: both represent the morphisms out of
`(B, B⁺)` whose map on adic spectra lands in the preimage of the rational subset `R(T/s)`.

The file also records that the rational subsets of `Spa(A, A⁺)` are images of open immersions from
affinoids (`TauCeti.AdicSpace.exists_ofPair_isOpenImmersion_range_eq`), stated for the affinoid adic
space `TauCeti.AdicSpace.ofPair` attached to a sheafy Huber pair.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.1, Lemma 8.1.
-/

public section

open CategoryTheory TopologicalSpace

namespace TauCeti.Huber

open ValuationSpectrum PairOfDefinition

universe u

namespace IsCompletedPushout

variable {A B E : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [CommRing E] [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E] [IsHuberRing E]
  [CompleteSpace E] [T2Space E]

open scoped Classical in
/-- **The base change of a sheafy Huber pair along a rational localization is sheafy.** Let
`(E, E⁺)` be a complete Hausdorff completed pushout of `f : (A, A⁺) → (B, B⁺)` and of the rational
localization `(A, A⁺) → (A⟨T/s⟩, A⟨T/s⟩⁺)`, where the images of `T` generate an open ideal of `B`.
If `(B, B⁺)` is sheafy, then so is `(E, E⁺)`. -/
theorem isSheafyForEveryPresentation_of_rationalLocalizationPair {S : Pair A} {R : Pair B}
    {W : Pair E} (hR : IsSheafyForEveryPresentation R.plus) (f : Pair.Hom S R)
    (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus) (T : Finset A) (s : A)
    (L : Type u) [CommRing L] [Algebra A L] [IsLocalization.Away s L]
    (hden : P.HasDenominatorPower T s L)
    (hT : IsOpen (Ideal.span ((T.image f.toRingHom : Finset B) : Set B) : Set B)) :
    letI := P.locUniformSpace T s L hden
    haveI := P.isUniformAddGroup_locUniformSpace T s L hden
    haveI := P.isTopologicalRing_locUniformSpace T s L hden
    haveI := P.isHuberRing_completion_locTopology T s L hden
    ∀ {i : Pair.Hom R W} {j : Pair.Hom (P.rationalLocalizationPair S hP T s L hden) W},
      IsCompletedPushout f (P.toCompletionLocHom S hP T s L hden) i j →
        IsSheafyForEveryPresentation W.plus := by
  let := P.locUniformSpace T s L hden
  have := P.isUniformAddGroup_locUniformSpace T s L hden
  have := P.isTopologicalRing_locUniformSpace T s L hden
  have := P.isHuberRing_completion_locTopology T s L hden
  intro i j h
  -- the rational localization `R'` of `R` at the images of `T` and `s`
  obtain ⟨Q, hQ, -⟩ := hR.exists_compatible_isSheaf
  let T' := T.image f.toRingHom
  let s' := f.toRingHom s
  let L' := Localization.Away s'
  have hden' := Q.hasDenominatorPower_of_isOpen_span T' s' L' hT
  let := Q.locUniformSpace T' s' L' hden'
  have := Q.isUniformAddGroup_locUniformSpace T' s' L' hden'
  have := Q.isTopologicalRing_locUniformSpace T' s' L' hden'
  have := Q.isHuberRing_completion_locTopology T' s' L' hden'
  let ι := P.toCompletionLocHom S hP T s L hden
  let κ := Q.toCompletionLocHom R hQ T' s' L' hden'
  have hR' := isSheafyForEveryPresentation_rationalLocalizationPair Q R hQ T' s' L' hden' hT hR
  -- `i` extends to `R'`, since `Spa(i)` lands in the preimage of `R(T/s)`
  have hi (w : spa W.plus) : i.spaComap w ∈ Subtype.val ⁻¹' rationalSubset R.plus T' s' := by
    rw [← Pair.Hom.spaComap_preimage_rationalSubset, Set.mem_preimage,
      ← Function.comp_apply (f := f.spaComap), ← Pair.Hom.spaComap_comp, h.condition,
      Pair.Hom.spaComap_comp]
    exact P.spaComap_toCompletionLocHom_mem_rationalSubset S hP T s L hden _
  obtain ⟨α, hα, -⟩ :=
    Q.existsUnique_pairHom_of_forall_spaComap_mem_rationalSubset R hQ T' s' L' hden' i hi
  -- `f` extends to `β₀ : A⟨T/s⟩ → R'`, which glues with `κ` to `β : W → R'`
  let β₀ := pairHomOfSpaComapImageSubset P S hP T s L hden Q R hQ T' s' L' hden' f <| by
    rw [← Pair.Hom.spaComap_preimage_rationalSubset]
    exact Set.image_preimage_subset _ _
  have hβ₀ : β₀.comp ι = κ.comp f :=
    pairHomOfSpaComapImageSubset_comp_toCompletionLocHom P S hP T s L hden Q R hQ T' s' L' hden' f _
  let β := h.desc κ β₀ hβ₀.symm
  have hβi : β.comp i = κ := h.desc_comp_left _ _ _
  have hβj : β.comp j = β₀ := h.desc_comp_right _ _ _
  refine hR'.of_comp_eq_id_of_comp_eq_id α β ?_ ?_
  · refine Q.rationalLocalizationPair_hom_ext R hQ T' s' L' hden' ?_
    rw [Pair.Hom.comp_assoc, hα, hβi, Pair.Hom.id_comp]
  · refine h.hom_ext (by rw [Pair.Hom.comp_assoc, hβi, hα, Pair.Hom.id_comp])
      (P.rationalLocalizationPair_hom_ext S hP T s L hden ?_)
    rw [Pair.Hom.comp_assoc α β j, hβj, Pair.Hom.comp_assoc, hβ₀, ← Pair.Hom.comp_assoc, hα,
      h.condition, Pair.Hom.id_comp]

end IsCompletedPushout

end TauCeti.Huber

namespace TauCeti.AdicSpace

open Huber PreAdicSpace ValuationSpectrum

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  {S : Pair A}

/-- **Rational subsets of an affinoid are affinoid.** A rational subset of `Spa(A, A⁺)` is the image
of an open immersion from `Spa` of a complete Hausdorff sheafy Huber pair. -/
theorem exists_ofPair_isOpenImmersion_range_eq (hS : IsSheafyForEveryPresentation S.plus)
    {F : Finset A} {s : A} (hF : IsOpen (Ideal.span (F : Set A) : Set A)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : UniformSpace R) (_ : IsUniformAddGroup R)
      (_ : IsTopologicalRing R) (_ : IsHuberRing R) (_ : CompleteSpace R) (_ : T2Space R)
      (U : Pair R) (hU : IsSheafyForEveryPresentation U.plus) (g : ofPair U hU ⟶ ofPair S hS),
      PreAdicSpace.IsOpenImmersion g.hom ∧ Set.range g.hom.base =
        ofPairHomeomorph S hS ⁻¹' (spaBasicOpen S.plus F s : Set (spa S.plus)) := by
  obtain ⟨P, hP, -⟩ := hS.exists_compatible_isSheaf
  let L := Localization.Away s
  have hden := P.hasDenominatorPower_of_isOpen_span F s L hF
  let := P.locUniformSpace F s L hden
  have := P.isUniformAddGroup_locUniformSpace F s L hden
  have := P.isTopologicalRing_locUniformSpace F s L hden
  have := P.isHuberRing_completion_locTopology F s L hden
  have hloc := isSheafyForEveryPresentation_rationalLocalizationPair P S hP F s L hden hF hS
  exact ⟨UniformSpace.Completion L, _, _, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, _, hloc, _,
    isOpenImmersion_comapOfPair_toCompletionLocHom P S hP F s L hden hF hS hloc,
    range_comapOfPair_toCompletionLocHom P S hP F s L hden hS hloc⟩

end TauCeti.AdicSpace
