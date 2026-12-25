/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.RationalOpen
import TauCeti.RingTheory.Huber.LocalizationTopology.IdealQuotient

/-!
# Closed immersions of adic spaces are finite

A morphism of adic spaces which is a closed immersion of the underlying pre-adic spaces is finite
(Huber 1996, 1.4.5).

The charts of a closed immersion are quotient morphisms `Spa(A ⧸ J) ⟶ Spa(A)` of Huber pairs which
need not be complete, whereas the charts of a finite morphism are complete and Hausdorff. Over the
rational subset `R({1}/1)`, which is the whole space, the quotient morphism is the morphism induced
by a quotient mapping of the completed pairs, and a quotient mapping is finite.

## Main results

* `TauCeti.AdicSpace.IsFinite.of_isClosedImmersion`: closed immersions are finite.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §1.4, 1.4.5.
-/

public section

open CategoryTheory TopologicalSpace Topology

namespace TauCeti.AdicSpace

open Huber Huber.PairOfDefinition ValuationSpectrum PreAdicSpace

universe u

/-- **Finite complete model of a quotient morphism.** For a sheafy Huber pair `(A, A⁺)` and an
ideal `J` with sheafy quotient pair, the quotient morphism `Spa(A ⧸ J) ⟶ Spa(A)` is isomorphic to
the morphism induced by a finite morphism of complete Hausdorff Huber pairs. -/
private theorem exists_isFinite_model_quotientComap {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsHuberRing A] (S : Pair A) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus) (J : Ideal A)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa (S.quotient J).plus))
      (presentationLimitPresheaf (P.quotient J) (S.quotient J).plus))
    (hsA : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : CompleteSpace B) (_ : T2Space B) (_ : IsHuberRing B)
      (U : Pair B) (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ U.plus)
      (C : Type u) (_ : CommRing C) (_ : UniformSpace C) (_ : IsUniformAddGroup C)
      (_ : IsTopologicalRing C) (_ : CompleteSpace C) (_ : T2Space C) (_ : IsHuberRing C)
      (W : Pair C) (R : PairOfDefinition C) (hR : R.ringOfDefinition ≤ W.plus)
      (φ : Pair.Hom U W) (_ : φ.IsFinite)
      (hsW : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa W.plus))
        (presentationLimitPresheaf R W.plus))
      (e : presentationLimitPreAdicSpace Q U.plus
          U.isRingOfIntegralElements.isPowerBounded_of_mem hQ ≅
        presentationLimitPreAdicSpace P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hP)
      (e' : presentationLimitPreAdicSpace R W.plus
          W.isRingOfIntegralElements.isPowerBounded_of_mem hR ≅
        presentationLimitPreAdicSpace (P.quotient J) (S.quotient J).plus
          (S.quotient J).isRingOfIntegralElements.isPowerBounded_of_mem
          (P.quotient_ringOfDefinition_le_quotient_plus hP J)),
      presentationLimitPreAdicSpaceComap φ.toRingHom φ.continuous_toRingHom φ.map_mem_plus
          U.isRingOfIntegralElements.isPowerBounded_of_mem
          W.isRingOfIntegralElements.isPowerBounded_of_mem hQ hR hsW ≫ e.hom =
        e'.hom ≫ presentationLimitPreAdicSpaceQuotientComap S P hP J hsheaf := by
  classical
  -- Complete both pairs by the rational localisation `R({1}/1)`, which is the whole space.
  let T : Finset A := {1}
  let s : A := 1
  have hT : IsOpen (Ideal.span (T : Set A) : Set A) := by simp [T]
  let L := Localization.Away s
  let L' := Localization.Away (Ideal.Quotient.mk J s)
  let T' : Finset (A ⧸ J) := T.image (Ideal.Quotient.mk J)
  have hT' : (T' : Set (A ⧸ J)) = Ideal.Quotient.mk J '' T := Finset.coe_image
  have hden := P.hasDenominatorPower_of_isOpen_span T s L hT
  have hden' := P.hasDenominatorPower_quotient J T s L hT' L' hden
  let _ := P.locUniformSpace T s L hden
  have _ := P.isUniformAddGroup_locUniformSpace T s L hden
  have _ := P.isTopologicalRing_locUniformSpace T s L hden
  have _ := P.isHuberRing_completion_locTopology T s L hden
  let _ := (P.quotient J).locUniformSpace T' (Ideal.Quotient.mk J s) L' hden'
  have _ := (P.quotient J).isUniformAddGroup_locUniformSpace T' (Ideal.Quotient.mk J s) L' hden'
  have _ := (P.quotient J).isTopologicalRing_locUniformSpace T' (Ideal.Quotient.mk J s) L' hden'
  have _ := (P.quotient J).isHuberRing_completion_locTopology T' (Ideal.Quotient.mk J s) L' hden'
  have hTq : IsOpen (Ideal.span (T' : Set (A ⧸ J)) : Set (A ⧸ J)) := by simp [T', T]
  have hPq := P.quotient_ringOfDefinition_le_quotient_plus hP J
  let Sloc := P.rationalLocalizationPair S hP T s L hden
  let Sloc' := (P.quotient J).rationalLocalizationPair (S.quotient J) hPq T'
    (Ideal.Quotient.mk J s) L' hden'
  let Ploc := P.completionLocalization T s L hden
  let Ploc' := (P.quotient J).completionLocalization T' (Ideal.Quotient.mk J s) L' hden'
  have hPloc := P.completionLocalization_ringOfDefinition_le_rationalLocalizationPair S hP T s L
    hden
  have hPloc' := (P.quotient J).completionLocalization_ringOfDefinition_le_rationalLocalizationPair
    (S.quotient J) hPq T' (Ideal.Quotient.mk J s) L' hden'
  have hsY := isSheaf_presentationLimitPresheaf_rationalLocalizationPair P S hP T s L hden hT hsA
  have hsX := isSheaf_presentationLimitPresheaf_rationalLocalizationPair (P.quotient J)
    (S.quotient J) hPq T' (Ideal.Quotient.mk J s) L' hden' hTq hsheaf
  obtain ⟨e, he⟩ := exists_iso_presentationLimitPreAdicSpaceComap_toCompletionLocHom_of_forall_mem
    P hP T s L hden hT (fun z ↦ by
      simp only [T, s, rationalSubset_singleton_one]; exact z.property) hsY
  obtain ⟨e', he'⟩ := exists_iso_presentationLimitPreAdicSpaceComap_toCompletionLocHom_of_forall_mem
    (P.quotient J) hPq T' (Ideal.Quotient.mk J s) L' hden' hTq (fun z ↦ by
      simp only [T', T, s, Finset.image_singleton, map_one, rationalSubset_singleton_one]
      exact z.property) hsX
  let π := P.completionLocQuotientPairHom J T s L hT' L' S hP hden
  have hπ : π.IsQuotientMapping :=
    P.isQuotientMapping_completionLocQuotientPairHom J T s L hT' L' S hP hden
  -- the completed square commutes, since `π` is compatible with the structure maps
  have hsq : presentationLimitPreAdicSpaceComap π.toRingHom π.continuous_toRingHom π.map_mem_plus
      Sloc.isRingOfIntegralElements.isPowerBounded_of_mem
      Sloc'.isRingOfIntegralElements.isPowerBounded_of_mem hPloc hPloc' hsX ≫ e.hom =
      e'.hom ≫ presentationLimitPreAdicSpaceQuotientComap S P hP J hsheaf := by
    rw [he, he', presentationLimitPreAdicSpaceQuotientComap_def,
      ← presentationLimitPreAdicSpaceComap_comp, ← presentationLimitPreAdicSpaceComap_comp]
    congr 1
    rw [toRingHom_completionLocQuotientPairHom, toRingHom_toCompletionLocHom,
      toRingHom_toCompletionLocHom]
    exact P.completionLocQuotientHom_comp_toCompletionLoc J T s L hT' L' hden
  exact ⟨UniformSpace.Completion L, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, Sloc, Ploc, hPloc,
    UniformSpace.Completion L', inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Sloc', Ploc', hPloc', π, hπ.isFinite, hsX,
    e, e', hsq⟩

/-- **Closed immersions are finite** (Huber 1996, 1.4.5): a morphism of adic spaces which is a
closed immersion of the underlying pre-adic spaces is finite. -/
theorem IsFinite.of_isClosedImmersion {X Y : AdicSpace.{u}} {f : X ⟶ Y}
    (hf : PreAdicSpace.IsClosedImmersion f.hom) : IsFinite f := by
  refine (isFinite_iff f).mpr <| (targetLocally_iff f).mpr fun y ↦ ?_
  obtain ⟨V, hyV, A, _, _, _, _, S, P, hP, J, -, hsheaf, eV, eU, hfac⟩ :=
    (isClosedImmersion_iff f.hom).mp hf y
  have hsA : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus) :=
    ObjectProperty.prop_of_iso isSheafy eV (isSheafy_restrict _ Y.property.isSheafy)
  obtain ⟨B, _, _, _, _, _, _, _, U, Q, hQ, C, _, _, _, _, _, _, _, W, R, hR, φ, hφ, hsW,
      e, e', hsq⟩ :=
    exists_isFinite_model_quotientComap S P hP J hsheaf hsA
  refine ⟨V, hyV, B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, U, Q, hQ, C, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, W, R, hR, φ, hφ, hsW,
    eV ≪≫ e.symm, eU ≪≫ e'.symm, ?_⟩
  rw [hfac]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc,
    reassoc_of% hsq, Iso.inv_hom_id_assoc]

end TauCeti.AdicSpace
