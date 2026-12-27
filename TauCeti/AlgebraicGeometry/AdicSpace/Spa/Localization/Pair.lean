/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.UniversalProperty.Pair
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.OpenEmbedding
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Recognizing rational localizations on adic spectra

The structure morphism of a completed rational localization identifies its spectrum with
the prescribed rational subset. Given another pair mapping homeomorphically onto this
subset on spectra, any comparison extending the structure morphism induces a homeomorphism
on spectra. For complete separated targets the comparison exists by
`existsUnique_pairHom_of_forall_spaComap_mem_rationalSubset`.

This uses the universal property and point comparison of Wedhorn, *Adic Spaces*, Lemma 8.1
and Proposition 8.2.
-/

public section

namespace TauCeti.Huber.PairOfDefinition

open ValuationSpectrum Topology

universe v

variable {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  (P : PairOfDefinition A) (U : Pair A) (hP : P.ringOfDefinition ≤ U.plus)
  (T : Finset A) (s : A) (S : Type v) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
  (hden : P.HasDenominatorPower T s S)

/-- On adic spectra the structure morphism of a rational pair is an open embedding with
image the defining rational subset. -/
theorem isOpenEmbedding_spaComap_toCompletionLocHom_and_range :
    letI := P.locUniformSpace T s S hden
    haveI := P.isUniformAddGroup_locUniformSpace T s S hden
    haveI := P.isTopologicalRing_locUniformSpace T s S hden
    haveI := P.isHuberRing_completion_locTopology T s S hden
    IsOpenEmbedding (P.toCompletionLocHom U hP T s S hden).spaComap ∧
      Set.range (P.toCompletionLocHom U hP T s S hden).spaComap =
        Subtype.val ⁻¹' rationalSubset U.plus T s := by
  let := P.locUniformSpace T s S hden
  have := P.isUniformAddGroup_locUniformSpace T s S hden
  have := P.isTopologicalRing_locUniformSpace T s S hden
  have := P.isHuberRing_completion_locTopology T s S hden
  let e := Homeomorph.setCongr (congrArg spa
    (P.rationalLocalizationPair_plus U hP T s S hden))
  have he : (P.toCompletionLocHom U hP T s S hden).spaComap =
      spaComapLoc P U.plus T s S hden ∘ e := by
    funext x
    apply Subtype.ext
    simp only [Pair.Hom.spaComap_val, toRingHom_toCompletionLocHom, Function.comp_apply,
      spaComapLoc_val, e, Homeomorph.setCongr_apply]
  rw [he, e.surjective.range_comp, range_spaComapLoc P U.plus hP]
  exact ⟨(isOpenEmbedding_spaComapLoc P U.plus hP T s S hden).comp e.isOpenEmbedding,
    Set.ext fun _ ↦ mem_spaBasicOpen⟩

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  {U} {V : Pair B}

/-- Suppose a map from the localization to a second Huber pair exhibits the same rational
subset on spectra. The comparison itself induces a homeomorphism on spectra. -/
theorem isHomeomorph_spaComap_of_comp_toCompletionLocHom :
    letI := P.locUniformSpace T s S hden
    haveI := P.isUniformAddGroup_locUniformSpace T s S hden
    haveI := P.isTopologicalRing_locUniformSpace T s S hden
    haveI := P.isHuberRing_completion_locTopology T s S hden
    ∀ (f : (P.rationalLocalizationPair U hP T s S hden).Hom V),
      IsEmbedding (f.comp (P.toCompletionLocHom U hP T s S hden)).spaComap →
      Set.range (f.comp (P.toCompletionLocHom U hP T s S hden)).spaComap =
        Subtype.val ⁻¹' rationalSubset U.plus T s →
      IsHomeomorph f.spaComap := by
  let := P.locUniformSpace T s S hden
  have := P.isUniformAddGroup_locUniformSpace T s S hden
  have := P.isTopologicalRing_locUniformSpace T s S hden
  have := P.isHuberRing_completion_locTopology T s S hden
  intro f he hr
  obtain ⟨hj, hjr⟩ :=
    P.isOpenEmbedding_spaComap_toCompletionLocHom_and_range U hP T s S hden
  rw [Pair.Hom.spaComap_comp] at he hr
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨hj.isEmbedding.of_comp_iff.mp he, ?_⟩
  intro x
  rw [← hjr] at hr
  obtain ⟨y, hy⟩ := hr.symm ▸ Set.mem_range_self
    (f := (P.toCompletionLocHom U hP T s S hden).spaComap) x
  exact ⟨y, hj.injective hy⟩

end TauCeti.Huber.PairOfDefinition
