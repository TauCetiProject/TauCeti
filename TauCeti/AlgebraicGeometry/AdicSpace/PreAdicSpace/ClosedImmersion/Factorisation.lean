/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Hom.Spa
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.ClosedImmersion.Basic

import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# The factorisation property of closed immersions

Let `(A, A⁺)` be a Huber pair, not necessarily complete, and `J ⊆ A` an ideal such that the
structure presheaf of `Spa(A ⧸ J, (A ⧸ J)⁺)` is a sheaf, so that there is a quotient morphism
`i : Spa(A ⧸ J, (A ⧸ J)⁺) ⟶ Spa(A, A⁺)`. This file proves its universal property: a morphism
`f : X ⟶ Spa(A, A⁺)` out of an adic space `X` factors through `i` exactly when its global-sections
map `A → 𝒪_X(X)` (`TauCeti.ValuationSpectrum.presentationLimitAppTop`) kills `J`, and the
factorisation is then unique. This is the closed-subspace counterpart of the universal property of
`Spec (A ⧸ J)` in algebraic geometry. The ideal `J` need not be closed and `Spa(A, A⁺)` need not be
sheafy; when both hold, `i` is a closed immersion of adic spaces
(`TauCeti.ValuationSpectrum.isClosedImmersion_presentationLimitPreAdicSpaceQuotientComap`).

* Necessity holds for every source: the global-sections map of `g ≫ i` is the quotient map
  `A → A ⧸ J` followed by the global-sections map of `g`, so it kills `J`.
* Uniqueness holds for every sheafy source: the quotient map is surjective, so `g ≫ i` determines
  the global-sections map of `g`, which determines `g`
  (`TauCeti.ValuationSpectrum.presentationLimitAppTop_injective`).
* For existence, the global-sections map of `f` descends to a continuous ring map
  `A ⧸ J → 𝒪_X(X)`. It carries `(A ⧸ J)⁺`, the integral closure of the image of `A⁺`, into the
  integral sections, because these are integrally closed in `𝒪_X(X)`. So it is the global-sections
  map of a morphism `X ⟶ Spa(A ⧸ J, (A ⧸ J)⁺)`
  (`TauCeti.ValuationSpectrum.exists_presentationLimitAppTop_eq`).

## Main results

* `TauCeti.ValuationSpectrum.presentationLimitAppTop_comp_quotientComap`: the global-sections map
  of `g ≫ i` is the quotient map followed by that of `g`.
* `TauCeti.ValuationSpectrum.le_ker_presentationLimitAppTop_comp_quotientComap`: the
  global-sections map of a morphism factoring through `i` kills `J`.
* `TauCeti.ValuationSpectrum.existsUnique_comp_presentationLimitPreAdicSpaceQuotientComap_eq`:
  a morphism out of an adic space whose global-sections map kills `J` factors uniquely through
  `i`.
* `TauCeti.ValuationSpectrum.exists_comp_presentationLimitPreAdicSpaceQuotientComap_eq_iff`: a
  morphism out of an adic space factors through `i` exactly when its global-sections map
  kills `J`.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Proposition 7.38, §8.1 and
  §8.3.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber TauCeti.Huber.PairOfDefinition PreAdicSpace

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {X : PreAdicSpace.{u}}

section Huber

variable [IsHuberRing A] (P : PairOfDefinition A) (S : Pair A)
  (hS : P.ringOfDefinition ≤ S.plus) (J : Ideal A)
  (hsheafJ : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa (S.quotient J).plus))
    (presentationLimitPresheaf (P.quotient J) (S.quotient J).plus))

/-- **Global sections of a morphism through the quotient morphism.** For an ideal `J` of a Huber
ring `A` and the quotient morphism `i : Spa(A ⧸ J, (A ⧸ J)⁺) ⟶ Spa(A, A⁺)`, the global-sections map
`A → 𝒪_X(X)` of `g ≫ i` is the quotient map `A → A ⧸ J` followed by that of `g`. -/
theorem presentationLimitAppTop_comp_quotientComap
    (g : X ⟶ presentationLimitPreAdicSpace (P.quotient J) (S.quotient J).plus
      (S.quotient J).isRingOfIntegralElements.isPowerBounded_of_mem
      (P.quotient_ringOfDefinition_le_quotient_plus hS J)) :
    presentationLimitAppTop P S.plus _ hS
        (g ≫ presentationLimitPreAdicSpaceQuotientComap S P hS J hsheafJ) =
      (presentationLimitAppTop (P.quotient J) (S.quotient J).plus _ _ g).comp
        (Ideal.Quotient.mk J) := by
  rw [presentationLimitAppTop_comp, presentationLimitPreAdicSpaceQuotientComap_def,
    presentationLimitAppTop_presentationLimitPreAdicSpaceComap, ← RingHom.comp_assoc,
    presentationLimitAppTop_eq_appTop_comp]

/-- **A morphism factoring through the quotient morphism kills `J` on global sections.** For an
ideal `J` of a Huber ring `A`, the global-sections map
`A → 𝒪_X(X)` of `g ≫ i`, for the quotient morphism `i : Spa(A ⧸ J, (A ⧸ J)⁺) ⟶ Spa(A, A⁺)`, kills
`J`. -/
theorem le_ker_presentationLimitAppTop_comp_quotientComap
    (g : X ⟶ presentationLimitPreAdicSpace (P.quotient J) (S.quotient J).plus
      (S.quotient J).isRingOfIntegralElements.isPowerBounded_of_mem
      (P.quotient_ringOfDefinition_le_quotient_plus hS J)) :
    J ≤ RingHom.ker (presentationLimitAppTop P S.plus _ hS
      (g ≫ presentationLimitPreAdicSpaceQuotientComap S P hS J hsheafJ)) := by
  intro a ha
  rw [presentationLimitAppTop_comp_quotientComap, RingHom.mem_ker, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

/-- **The factorisation property of the quotient morphism.** Let `A` be a Huber ring and `J` an
ideal, and suppose `Spa(A ⧸ J, (A ⧸ J)⁺)` is sheafy. Then a morphism `f : X ⟶ Spa(A, A⁺)` out of an
adic space whose global-sections map `A → 𝒪_X(X)` kills `J` factors uniquely through the quotient
morphism `Spa(A ⧸ J, (A ⧸ J)⁺) ⟶ Spa(A, A⁺)`. -/
theorem existsUnique_comp_presentationLimitPreAdicSpaceQuotientComap_eq (hX : isAdic X)
    (f : X ⟶ presentationLimitPreAdicSpace P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem
      hS)
    (hf : J ≤ RingHom.ker (presentationLimitAppTop P S.plus _ hS f)) :
    ∃! g, g ≫ presentationLimitPreAdicSpaceQuotientComap S P hS J hsheafJ = f := by
  -- the global-sections map of `f` descends to `A ⧸ J`
  let ψ := Ideal.Quotient.lift J (presentationLimitAppTop P S.plus _ hS f)
    fun _ ha ↦ RingHom.mem_ker.mp (hf ha)
  have hψ : Continuous ψ :=
    continuous_coinduced_dom.mpr (continuous_presentationLimitAppTop P S.plus _ hS f)
  -- it preserves integral elements, because the integral sections are integrally closed; `ψ'` is
  -- `ψ` with the sections written through `toRingPresheafedSpace`, as in the instance saying so,
  -- which agrees with the codomain of `ψ` only up to unfolding
  let ψ' : A ⧸ J →+* X.toRingPresheafedSpace.presheaf.obj (Opposite.op (⊤ : Opens X)) := ψ
  have hψplus : (S.quotient J).plus ≤ (X.plusSubring ⊤).comap ψ' := by
    rw [Pair.quotient_plus, Subring.integralClosure_subring_le_iff]
    exact Subring.map_le_iff_le_comap.mpr fun _ ha ↦
      presentationLimitAppTop_mem_plus P S.plus _ hS f ha
  obtain ⟨g, hg⟩ := exists_presentationLimitAppTop_eq (P.quotient J) (S.quotient J).plus
    (S.quotient J).isRingOfIntegralElements.isPowerBounded_of_mem
    (P.quotient_ringOfDefinition_le_quotient_plus hS J) hX ψ hψ hψplus
  have hgf : g ≫ presentationLimitPreAdicSpaceQuotientComap S P hS J hsheafJ = f :=
    presentationLimitAppTop_injective P S.plus _ hS hX.isSheafy <| by
      rw [presentationLimitAppTop_comp_quotientComap, hg, Ideal.Quotient.lift_comp_mk]
  refine ⟨g, hgf, fun g' hg' ↦ presentationLimitAppTop_injective _ _ _ _ hX.isSheafy <|
    Ideal.Quotient.ringHom_ext ?_⟩
  rw [← presentationLimitAppTop_comp_quotientComap P S hS J hsheafJ,
    ← presentationLimitAppTop_comp_quotientComap P S hS J hsheafJ, hg', hgf]

/-- **Morphisms into the closed subspace cut out by `J`.** Let `A` be a Huber ring and `J` an ideal,
and suppose `Spa(A ⧸ J, (A ⧸ J)⁺)` is sheafy. A morphism `f : X ⟶ Spa(A, A⁺)` out of an adic space
factors through the quotient morphism `Spa(A ⧸ J, (A ⧸ J)⁺) ⟶ Spa(A, A⁺)` exactly when its
global-sections map `A → 𝒪_X(X)` kills `J`; the factorisation is then unique
(`existsUnique_comp_presentationLimitPreAdicSpaceQuotientComap_eq`). -/
theorem exists_comp_presentationLimitPreAdicSpaceQuotientComap_eq_iff (hX : isAdic X)
    (f : X ⟶ presentationLimitPreAdicSpace P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem
      hS) :
    (∃ g, g ≫ presentationLimitPreAdicSpaceQuotientComap S P hS J hsheafJ = f) ↔
      J ≤ RingHom.ker (presentationLimitAppTop P S.plus _ hS f) := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hf ↦
    (existsUnique_comp_presentationLimitPreAdicSpaceQuotientComap_eq P S hS J hsheafJ hX
      f hf).exists⟩
  subst hg
  exact le_ker_presentationLimitAppTop_comp_quotientComap P S hS J hsheafJ g

end Huber

end TauCeti.ValuationSpectrum

end
