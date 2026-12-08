/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.ClosedImmersion.Basic

/-!
# Closed immersions of affinoid adic spaces from quotient mappings

Let `φ : (A, A⁺) → (B, B⁺)` be a quotient mapping of sheafy Huber pairs, that is, an open
surjection with `B⁺` the integral closure of the image of `A⁺`, and suppose its kernel is closed.
Then `Spa(B, B⁺) ⟶ Spa(A, A⁺)` is a closed immersion of adic spaces. This is the `ofPair` form of
the presentation-level criterion
`ValuationSpectrum.isClosedImmersion_presentationLimitPreAdicSpaceComap_of_isQuotientMapping`,
transported along the comparison isomorphisms with chosen sheafy presentations.

## Main results

* `TauCeti.AdicSpace.isClosedImmersion_comapOfPair_of_isQuotientMapping`: a quotient mapping of
  sheafy Huber pairs with closed kernel induces a closed immersion of adic spectra.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §1.2 and Proposition 1.2.2.
-/

public section

open CategoryTheory

namespace TauCeti.AdicSpace

open Huber

universe u

variable {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]

open ValuationSpectrum in
/-- **A quotient mapping of sheafy Huber pairs induces a closed immersion.** If
`φ : (A, A⁺) → (B, B⁺)` is an open surjection with closed kernel and `B⁺` the integral closure of
the image of `A⁺`, then `Spa(B, B⁺) ⟶ Spa(A, A⁺)` is a closed immersion. -/
theorem isClosedImmersion_comapOfPair_of_isQuotientMapping {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    {φ : Pair.Hom S T} (hφ : φ.IsQuotientMapping)
    (hker : IsClosed (RingHom.ker φ.toRingHom : Set A)) :
    PreAdicSpace.IsClosedImmersion (comapOfPair hS hT φ).hom := by
  obtain ⟨P, hP, -⟩ := hS.exists_compatible_isSheaf
  obtain ⟨P', hP', -⟩ := hT.exists_compatible_isSheaf
  -- transport along the comparison isomorphisms with the chosen presentations
  have hsq := congrArg InducedCategory.Hom.hom
    (ofPairIsoOfPresentation_hom_comapOfPresentation hS hT P hP P' hP' φ)
  simp only [ObjectProperty.FullSubcategory.comp_hom, comapOfPresentation_hom,
    presentationLimitPreAdicSpacePairComap_def] at hsq
  have hiso : PreAdicSpace.IsClosedImmersion
      ((comapOfPair hS hT φ).hom ≫ (ofPairIsoOfPresentation S hS P hP).hom.hom) := by
    rw [← hsq, MorphismProperty.cancel_left_of_respectsIso (@PreAdicSpace.IsClosedImmersion.{u})]
    exact isClosedImmersion_presentationLimitPreAdicSpaceComap_of_isQuotientMapping S P hP P' hP'
      φ hφ hker (hT.isSheaf P' hP')
  rwa [MorphismProperty.cancel_right_of_respectsIso (@PreAdicSpace.IsClosedImmersion.{u})] at hiso

end TauCeti.AdicSpace
