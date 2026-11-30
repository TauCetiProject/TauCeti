/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafForEveryPresentation
public import TauCeti.RingTheory.Huber.LocalizationTopology.Pair

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.OpenImmersion

/-!
# Rational-localization permanence for `IsSheafyForEveryPresentation`

If a Huber pair `(A, A⁺)` satisfies `IsSheafyForEveryPresentation`, then every completed rational
localisation `(A⟨T/s⟩, A_U⁺)` (for `T` spanning an open ideal) also satisfies
`IsSheafyForEveryPresentation`. This combines the open-immersion comparison for structure presheaves
(`isSheaf_presentationLimitPresheaf_rationalLocalizationPair`) with pair-of-definition independence
(`isSheafyForEveryPresentation_iff_isRingOfIntegralElements_and_isSheaf`).

## Main results

* `TauCeti.Huber.isSheafyForEveryPresentation_rationalLocalizationPair` : rational localisation
  preserves `IsSheafyForEveryPresentation`.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.1–8.2, Remarks 8.4 and 8.8.
-/

public section

open TauCeti.ValuationSpectrum

namespace TauCeti.Huber

universe v

/-- Rational localisation preserves `TauCeti.Huber.IsSheafyForEveryPresentation`. -/
theorem isSheafyForEveryPresentation_rationalLocalizationPair {A : Type v} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A] (P : PairOfDefinition A)
    (S : Pair A) (hP : P.ringOfDefinition ≤ S.plus) (T : Finset A) (s : A) (L : Type v)
    [CommRing L] [Algebra A L] [IsLocalization.Away s L] (hden : P.HasDenominatorPower T s L)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) (hS : IsSheafyForEveryPresentation S.plus) :
    letI := P.locUniformSpace T s L hden
    haveI := P.isUniformAddGroup_locUniformSpace T s L hden
    haveI := P.isTopologicalRing_locUniformSpace T s L hden
    haveI := P.isHuberRing_completion_locTopology T s L hden
    IsSheafyForEveryPresentation (P.rationalLocalizationPair S hP T s L hden).plus :=
  letI := P.locUniformSpace T s L hden
  haveI := P.isUniformAddGroup_locUniformSpace T s L hden
  haveI := P.isTopologicalRing_locUniformSpace T s L hden
  haveI := P.isHuberRing_completion_locTopology T s L hden
  (isSheafyForEveryPresentation_iff_isRingOfIntegralElements_and_isSheaf _).mpr
    ⟨(P.rationalLocalizationPair S hP T s L hden).isRingOfIntegralElements,
      isSheaf_presentationLimitPresheaf_rationalLocalizationPair P S hP T s L hden hT
        (hS.isSheaf P hP)⟩

end TauCeti.Huber

end
