/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.UniversalProperty.Pair
public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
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

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  (P : PairOfDefinition A) (U : Pair A) (hP : P.ringOfDefinition ≤ U.plus)
  (T : Finset A) (s : A) (hden : P.HasDenominatorPower T s (Localization.Away s))

/-- On adic spectra the structure morphism of a rational pair is an open embedding with
image the defining rational subset. -/
theorem isOpenEmbedding_spaComap_toCompletionLocHom_and_range :
    IsOpenEmbedding (P.toCompletionLocHom U hP T s _ hden).spaComap ∧
      Set.range (P.toCompletionLocHom U hP T s _ hden).spaComap =
        Subtype.val ⁻¹' rationalSubset U.plus T s := by
  let e := Homeomorph.setCongr (congrArg spa
    (P.rationalLocalizationPair_plus U hP T s _ hden))
  have he : (P.toCompletionLocHom U hP T s _ hden).spaComap =
      spaComapLoc P U.plus T s _ hden ∘ e := by
    funext x
    apply Subtype.ext
    simp only [Pair.Hom.spaComap_val, toRingHom_toCompletionLocHom, Function.comp_apply,
      spaComapLoc_val, e, Homeomorph.setCongr_apply]
  rw [he, e.surjective.range_comp, range_spaComapLoc P U.plus hP]
  exact ⟨(isOpenEmbedding_spaComapLoc P U.plus hP T s _ hden).comp e.isOpenEmbedding,
    Set.ext fun _ ↦ mem_spaBasicOpen⟩

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  {U} {V : Pair B}

/-- Suppose a map from the localization to a second Huber pair exhibits the same rational
subset on spectra. The comparison itself induces a homeomorphism on spectra. -/
theorem isHomeomorph_spaComap_of_comp_toCompletionLocHom
    (f : (P.rationalLocalizationPair U hP T s _ hden).Hom V)
    (he : IsEmbedding (f.comp (P.toCompletionLocHom U hP T s _ hden)).spaComap)
    (hr : Set.range (f.comp (P.toCompletionLocHom U hP T s _ hden)).spaComap =
      Subtype.val ⁻¹' rationalSubset U.plus T s) :
    IsHomeomorph f.spaComap := by
  obtain ⟨hj, hjr⟩ :=
    P.isOpenEmbedding_spaComap_toCompletionLocHom_and_range U hP T s hden
  rw [Pair.Hom.spaComap_comp] at he hr
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨hj.isEmbedding.of_comp_iff.mp he, ?_⟩
  intro x
  rw [← hjr] at hr
  obtain ⟨y, hy⟩ := hr.symm ▸ Set.mem_range_self
    (f := (P.toCompletionLocHom U hP T s _ hden).spaComap) x
  exact ⟨y, hj.injective hy⟩

end TauCeti.Huber.PairOfDefinition
