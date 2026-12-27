/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Invariant.Quotient
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.Pair
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Surjective
public import TauCeti.RingTheory.Huber.LocalizationTopology.Invariant

/-!
# Comparing rational localizations with invariants

An equivariant embedding on adic spectra descends to an embedding on invariant spectra.
For a rational localization pulled back from the fixed pair this gives the same rational
subset downstairs. The comparison from the localized fixed pair to the fixed localized
pair thus induces a homeomorphism on spectra and recovers the plus ring by pullback.

## References

* D. Hansen, *Quotients of adic spaces by finite groups*, Theorem 3.1.
* A. Caraiani, D. Gulotta and C. Johansson, *Vanishing theorems for Shimura varieties at
  unipotent level*, Proposition 2.1.3(2), for the perfectoid comparison problem.
-/

public noncomputable section

namespace TauCeti.Huber

open ValuationSpectrum Topology PairOfDefinition invariantPair

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G A] [ContinuousConstSMul G A]
  (P : PairOfDefinition A) (U : Pair A) (hP : P.ringOfDefinition ≤ U.plus)
  (T : Finset (FixedPoints.subring A G)) (s : FixedPoints.subring A G)
  (hd' : P.HasDenominatorPower (T.map (Function.Embedding.subtype _)) (s : A)
    (Localization.Away (s : A)))
  (Q : PairOfDefinition (FixedPoints.subring A G))
  (hQ : Q.ringOfDefinition ≤ (invariantPair G U).plus)
  (hd : Q.HasDenominatorPower T s (Localization.Away s))
  [IsInvariantSubring G U.plus]

/-- The comparison identifies the two adic spectra homeomorphically. -/
theorem isHomeomorph_spaComap_ratLocInvariantPairHom :
    IsHomeomorph (ratLocInvariantPairHom P U hP T s hd' Q hQ hd).spaComap := by
  obtain ⟨he, hr⟩ := P.isOpenEmbedding_spaComap_toCompletionLocHom_and_range U hP _ _ _ hd'
  apply Q.isHomeomorph_spaComap_of_comp_toCompletionLocHom hQ T s _ hd
  · rw [ratLocInvariantPairHom_comp_toCompletionLocHom]
    exact isEmbedding_spaComap_map _ _ he.isEmbedding
  · rw [ratLocInvariantPairHom_comp_toCompletionLocHom, range_spaComap_map, hr,
      ← spaComap_inclusion_preimage_rationalSubset G U T s,
      Set.image_preimage_eq _ (isOpenQuotientMap_spaComap_inclusion G U).surjective]

/-- Pulling back the plus ring along the comparison recovers the localized plus ring. -/
theorem comap_plus_ratLocInvariantPairHom :
    (invariantPair G (P.rationalLocalizationPair U hP _ _ _ hd')).plus.comap
        (ratLocInvariantPairHom P U hP T s hd' Q hQ hd).toRingHom =
      (Q.rationalLocalizationPair (invariantPair G U) hQ T s _ hd).plus :=
  (ratLocInvariantPairHom P U hP T s hd' Q hQ hd).comap_plus_of_surjective_spaComap
    (isHomeomorph_spaComap_ratLocInvariantPairHom P U hP T s hd' Q hQ hd).surjective

/-- For a uniform source, the comparison is a closed embedding on rings, so density
suffices for surjectivity. -/
theorem isClosedEmbedding_ratLocInvariantPairHom [IsUniform (ratLoc Q T s hd)] :
    IsClosedEmbedding (ratLocInvariantPairHom P U hP T s hd' Q hQ hd).toRingHom := by
  let k := ratLocInvariantPairHom P U hP T s hd' Q hQ hd
  have h := isHomeomorph_spaComap_ratLocInvariantPairHom P U hP T s hd' Q hQ hd
  exact (AddMonoidHom.isUniformEmbedding_of_isEmbedding (f := k.toRingHom)
    (k.isInducing_of_surjective_spaComap h.surjective).isEmbedding).isClosedEmbedding

end TauCeti.Huber
