/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Basic
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Frobenius data under conjugation

Let `F` and `F'` be fields, `F^alg = AlgebraicClosure F`, and `σ : F^alg ≃+* F'^alg` a ring
isomorphism that restricts to an isomorphism `τ : F ≃+* F'`
(`σ (algebraMap x) = algebraMap (τ x)`), such as a complex conjugation of `F^alg` over a CM field
`F = F'`. Conjugation by `σ` (`RingEquiv.conjAbsoluteGaloisGroup`) carries Frobenius elements to
Frobenius elements (`IsArithFrobAtIntegralPrime.algAutCongr`), so a Frobenius datum `(w, Q, s)` over
`F` is sent to the Frobenius datum `(τ w, σ Q, σ s σ⁻¹)` over `F'`.

## Main definitions

* `TauCeti.GaloisRep.FrobeniusDatum.map`: the transport `(w, Q, s) ↦ (τ w, σ Q, σ s σ⁻¹)`, with
  its components `FrobeniusDatum.place_map`, `FrobeniusDatum.primeAbove_map` and
  `FrobeniusDatum.frob_map`.

## Provenance

Adapted from the proof of `New.Selmer.attached_comp_conjGal` in
`src/New/Congruences/GaloisRepresentations/AttachedRepresentations.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`), there for complex
conjugation `conjGal` of a CM field; here for any ring isomorphism `F^alg ≃+* F'^alg` carrying `F`
onto `F'`.
-/

public section

noncomputable section

open NumberField IsDedekindDomain

namespace TauCeti.GaloisRep

variable {F F' : Type*} [Field F] [Field F'] {τ : F ≃+* F'}
  {σ : AlgebraicClosure F ≃+* AlgebraicClosure F'}

variable (τ σ) in
/-- **Transport of a Frobenius datum** `(w, Q, s)` over `F` along a ring isomorphism
`σ : F^alg ≃+* F'^alg` that restricts to an isomorphism `τ : F ≃+* F'`: the datum
`(τ w, σ Q, σ s σ⁻¹)` over `F'`. -/
def FrobeniusDatum.map
    (hσ : ∀ x : F, σ (algebraMap F (AlgebraicClosure F) x) = algebraMap F' _ (τ x))
    (y : FrobeniusDatum F) : FrobeniusDatum F' where
  place := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) y.place
  prime_natCard := by
    rw [HeightOneSpectrum.asIdeal_equivOfRingEquiv, ← Submodule.cardQuot_apply,
      Ideal.cardQuot_map_of_ringEquiv, Submodule.cardQuot_apply]
    exact y.prime_natCard
  primeAbove := y.primeAbove.map (σ.integralClosureRingEquiv (𝓞 F) (𝓞 F'))
  isMaximal_primeAbove := Ideal.map_isMaximal_of_equiv _
  under_primeAbove := by
    rw [RingEquiv.under_map_integralClosureRingEquiv_ringOfIntegers hσ, y.under_primeAbove,
      HeightOneSpectrum.asIdeal_equivOfRingEquiv]
  frob := τ.conjAbsoluteGaloisGroup σ hσ y.frob
  isArithFrobAtIntegralPrime_inv_frob := by
    rw [← map_inv, RingEquiv.algAutCongrContinuousMulEquiv_absoluteGaloisGroup_apply]
    exact y.isArithFrobAtIntegralPrime_inv_frob.algAutCongr hσ

/-- The place of the transported datum is the transport `τ w` of the place `w`. -/
@[simp]
theorem FrobeniusDatum.place_map
    (hσ : ∀ x : F, σ (algebraMap F (AlgebraicClosure F) x) = algebraMap F' _ (τ x))
    (y : FrobeniusDatum F) :
    (y.map τ σ hσ).place =
      HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) y.place :=
  (rfl)

/-- The prime of the transported datum is the image `σ Q` of the prime `Q`. -/
@[simp]
theorem FrobeniusDatum.primeAbove_map
    (hσ : ∀ x : F, σ (algebraMap F (AlgebraicClosure F) x) = algebraMap F' _ (τ x))
    (y : FrobeniusDatum F) :
    (y.map τ σ hσ).primeAbove =
      y.primeAbove.map (σ.integralClosureRingEquiv (𝓞 F) (𝓞 F')) :=
  (rfl)

/-- The Frobenius element of the transported datum is the conjugate `σ s σ⁻¹`. -/
@[simp]
theorem FrobeniusDatum.frob_map
    (hσ : ∀ x : F, σ (algebraMap F (AlgebraicClosure F) x) = algebraMap F' _ (τ x))
    (y : FrobeniusDatum F) :
    (y.map τ σ hσ).frob = τ.conjAbsoluteGaloisGroup σ hσ y.frob :=
  (rfl)

end TauCeti.GaloisRep
