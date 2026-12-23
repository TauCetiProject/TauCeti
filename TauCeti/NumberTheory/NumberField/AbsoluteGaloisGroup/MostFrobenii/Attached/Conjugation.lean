/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached.Basic
public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Frobenius data and attachment under conjugation

Let `F` be a field, `F^alg = AlgebraicClosure F`, and `σ` a ring automorphism of `F^alg` that
restricts to an automorphism `τ` of `F` (`σ (algebraMap x) = algebraMap (τ x)`), such as a
complex conjugation of `F^alg` over a CM field `F`. Then `σ` is not `F`-linear, but conjugation by
`σ` is an automorphism `c = σ (·) σ⁻¹` of `G_F` (`TauCeti.GaloisRep.conjAbsoluteGaloisGroup`, an
isomorphism of topological groups).

Conjugation carries Frobenius elements to Frobenius elements
(`IsArithFrobAtIntegralPrime.algAutCongr`), so a Frobenius datum `(w, Q, s)` is sent to
`(τ w, σ Q, σ s σ⁻¹)` (`TauCeti.GaloisRep.FrobeniusDatum.map`). So if a representation `ρ`, read
in `G_F` through `j`, is attached to a system `P` of polynomials along most Frobenii, then `ρ`, read
through `c ∘ j`, is attached to `w ↦ P (τ⁻¹ w)`
(`TauCeti.ContinuousRep.IsAttached.comp_conjAbsoluteGaloisGroup`). For a CM field and a complex
conjugation `σ`, this is the attachment of `ρ ∘ c` to the Hecke polynomials at the conjugate places.

## Main definitions

* `TauCeti.GaloisRep.conjAbsoluteGaloisGroup`: conjugation by `σ` on `G_F`.
* `TauCeti.GaloisRep.FrobeniusDatum.map`: the transport `(w, Q, s) ↦ (τ w, σ Q, σ s σ⁻¹)`.

## Main results

* `TauCeti.ContinuousRep.IsAttached.comp_conjAbsoluteGaloisGroup`: attachment along a conjugation.

## Provenance

Adapted from `New.Selmer.attached_comp_conjGal` in
`src/New/Congruences/GaloisRepresentations/AttachedRepresentations.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`), there for complex
conjugation `conjGal` of a CM field and `j = id`; here for any ring automorphism of `F^alg`
preserving `F` and any `j`.
-/

public section

noncomputable section

open NumberField IsDedekindDomain Filter Topology

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F] {τ : F ≃+* F} {σ : AlgebraicClosure F ≃+* AlgebraicClosure F}

variable (τ σ) in
/-- Conjugation `g ↦ σ g σ⁻¹` of `G_F` by a ring automorphism `σ` of `F^alg` restricting to an
automorphism `τ` of `F`, as an isomorphism of topological groups. -/
abbrev conjAbsoluteGaloisGroup
    (hσ : ∀ x : F, σ (algebraMap F (AlgebraicClosure F) x) = algebraMap F _ (τ x)) :
    Field.absoluteGaloisGroup F ≃ₜ* Field.absoluteGaloisGroup F :=
  RingEquiv.algAutCongrContinuousMulEquiv τ σ hσ

variable (τ σ) in
/-- **Transport of a Frobenius datum** `(w, Q, s)` along a ring automorphism `σ` of `F^alg` that
restricts to an automorphism `τ` of `F`: the datum `(τ w, σ Q, σ s σ⁻¹)`. -/
@[expose] def FrobeniusDatum.map
    (hσ : ∀ x : F, σ (algebraMap F (AlgebraicClosure F) x) = algebraMap F _ (τ x))
    (y : FrobeniusDatum F) : FrobeniusDatum F where
  place := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) y.place
  prime_natCard := by
    rw [HeightOneSpectrum.asIdeal_equivOfRingEquiv, ← Submodule.cardQuot_apply,
      Ideal.cardQuot_map_of_ringEquiv]
    exact y.prime_natCard
  primeAbove := y.primeAbove.map (σ.integralClosureRingEquiv F).toRingHom
  isMaximal_primeAbove := by
    rw [RingEquiv.toRingHom_eq_coe]
    exact Ideal.map_isMaximal_of_equiv _
  under_primeAbove := by
    rw [RingEquiv.under_map_integralClosureRingEquiv hσ, y.under_primeAbove,
      HeightOneSpectrum.asIdeal_equivOfRingEquiv]
  frob := conjAbsoluteGaloisGroup τ σ hσ y.frob
  isArithFrobAtIntegralPrime_inv_frob := by
    rw [← map_inv, RingEquiv.algAutCongrContinuousMulEquiv_absoluteGaloisGroup_apply]
    exact y.isArithFrobAtIntegralPrime_inv_frob.algAutCongr hσ

/-- The place of the transported datum is the transport `τ w` of the place `w`. -/
@[simp]
theorem FrobeniusDatum.place_map
    (hσ : ∀ x : F, σ (algebraMap F (AlgebraicClosure F) x) = algebraMap F _ (τ x))
    (y : FrobeniusDatum F) :
    (y.map τ σ hσ).place =
      HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) y.place :=
  rfl

/-- The Frobenius element of the transported datum is the conjugate `σ s σ⁻¹`. -/
@[simp]
theorem FrobeniusDatum.frob_map
    (hσ : ∀ x : F, σ (algebraMap F (AlgebraicClosure F) x) = algebraMap F _ (τ x))
    (y : FrobeniusDatum F) :
    (y.map τ σ hσ).frob = conjAbsoluteGaloisGroup τ σ hσ y.frob :=
  rfl

end TauCeti.GaloisRep

namespace TauCeti.ContinuousRep.IsAttached

open GaloisRep Polynomial

variable {F H K M : Type*} [Field F] [Monoid H] [TopologicalSpace H] [Field K]
  [TopologicalSpace K] [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]
  {ρ : ContinuousRep H K M} {P : HeightOneSpectrum (𝓞 F) → K[X]}
  {j : H → Field.absoluteGaloisGroup F} {τ : F ≃+* F}
  {σ : AlgebraicClosure F ≃+* AlgebraicClosure F}

/-- **Attachment along a conjugation.** Let `σ` be a ring automorphism of `F^alg` restricting to an
automorphism `τ` of `F`, and `c = σ (·) σ⁻¹` the induced automorphism of `G_F`. If `ρ`, read through
`j`, is attached to `P`, then `ρ`, read through `c ∘ j`, is attached to `w ↦ P (τ⁻¹ w)`. -/
theorem comp_conjAbsoluteGaloisGroup (hρ : ρ.IsAttached P j)
    (hσ : ∀ x : F, σ (algebraMap F (AlgebraicClosure F) x) = algebraMap F _ (τ x)) :
    ρ.IsAttached
      (fun w ↦ P (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ.symm) w))
      (conjAbsoluteGaloisGroup τ σ hσ ∘ j) := by
  set c := conjAbsoluteGaloisGroup τ σ hσ
  have hc : IsOpenEmbedding c := c.toHomeomorph.isOpenEmbedding
  have hσ' := RingEquiv.symm_apply_algebraMap_of_compat hσ
  refine ⟨hρ.isSemisimple, hc.isOpenMap.comp hρ.isOpenMap, fun U hU ↦ ?_⟩
  refine (eventually_mostFrobenii_of_isOpenEmbedding hc
    (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ))
    (hρ.eventually_coeff_mem hU)).mono fun y hy x hx ↦ ?_
  refine hy (y.map τ.symm σ.symm hσ') ?_ ?_ x ?_
  · rw [FrobeniusDatum.place_map, ← RingOfIntegers.mapRingEquiv_symm,
      ← HeightOneSpectrum.equivOfRingEquiv_symm,
      Equiv.apply_symm_apply]
  · rw [FrobeniusDatum.frob_map, conjAbsoluteGaloisGroup,
      ← RingEquiv.algAutCongrContinuousMulEquiv_symm τ σ hσ]
    exact c.apply_symm_apply _
  · rw [FrobeniusDatum.frob_map, ← hx, Function.comp_apply, conjAbsoluteGaloisGroup,
      ← RingEquiv.algAutCongrContinuousMulEquiv_symm τ σ hσ]
    exact (c.symm_apply_apply _).symm

end TauCeti.ContinuousRep.IsAttached
