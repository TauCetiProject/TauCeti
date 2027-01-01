/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Conjugation
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Attachment under conjugation

Let `F` and `F'` be fields, `F^alg = AlgebraicClosure F`, and `σ : F^alg ≃+* F'^alg` a ring
isomorphism that restricts to an isomorphism `τ : F ≃+* F'`
(`σ (algebraMap x) = algebraMap (τ x)`), such as a complex conjugation of `F^alg` over a CM field
`F = F'`. In that case `σ` need not be `F`-linear (it is exactly when `τ = id`), but in general
conjugation by `σ` is an isomorphism of topological groups `c = σ (·) σ⁻¹ : G_F ≃ₜ* G_F'`
(`RingEquiv.conjAbsoluteGaloisGroup`).

Conjugation carries Frobenius elements to Frobenius elements
(`IsArithFrobAtIntegralPrime.algAutCongr`), so a Frobenius datum `(w, Q, s)` over `F` is sent to
`(τ w, σ Q, σ s σ⁻¹)` over `F'` (`TauCeti.GaloisRep.FrobeniusDatum.map`). So if a representation
`ρ`, read in `G_F` through `j`, is attached to a system `P` of polynomials along most Frobenii, then
`ρ`, read in `G_F'` through `c ∘ j`, is attached to `w ↦ P (τ⁻¹ w)`
(`TauCeti.ContinuousRep.IsAttached.conjAbsoluteGaloisGroup_comp`). For a CM field and a complex
conjugation `σ`, this is the attachment of `ρ ∘ c` to the Hecke polynomials at the conjugate places.

## Main results

* `TauCeti.ContinuousRep.IsAttached.conjAbsoluteGaloisGroup_comp`: attachment along a conjugation.

## Provenance

Adapted from `New.Selmer.attached_comp_conjGal` in
`src/New/Congruences/GaloisRepresentations/AttachedRepresentations.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`), there for complex
conjugation `conjGal` of a CM field and `j = id`; here for any ring isomorphism `F^alg ≃+* F'^alg`
carrying `F` onto `F'` and any `j`.
-/

public section

open NumberField IsDedekindDomain Filter Topology

namespace TauCeti.ContinuousRep.IsAttached

open GaloisRep Polynomial

variable {F F' H K M : Type*} [Field F] [Field F'] [Monoid H] [TopologicalSpace H] [Field K]
  [TopologicalSpace K] [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]
  {ρ : ContinuousRep H K M} {P : HeightOneSpectrum (𝓞 F) → K[X]}
  {j : H → Field.absoluteGaloisGroup F} {τ : F ≃+* F'}
  {σ : AlgebraicClosure F ≃+* AlgebraicClosure F'}

/-- **Attachment along a conjugation.** Let `σ : F^alg ≃+* F'^alg` be a ring isomorphism
restricting to `τ : F ≃+* F'`, and `c = σ (·) σ⁻¹ : G_F ≃ₜ* G_F'` the induced isomorphism. If `ρ`,
read in `G_F` through `j`, is attached to `P`, then `ρ`, read in `G_F'` through `c ∘ j`, is attached
to `w ↦ P (τ⁻¹ w)`. -/
theorem conjAbsoluteGaloisGroup_comp (hρ : ρ.IsAttached P j)
    (hσ : ∀ x : F, σ (algebraMap F (AlgebraicClosure F) x) = algebraMap F' _ (τ x)) :
    ρ.IsAttached
      (fun w ↦ P (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ.symm) w))
      (τ.conjAbsoluteGaloisGroup σ hσ ∘ j) := by
  set c := τ.conjAbsoluteGaloisGroup σ hσ
  have hc : IsOpenEmbedding c := c.toHomeomorph.isOpenEmbedding
  have hσ' := RingEquiv.symm_apply_algebraMap_of_compat hσ
  refine ⟨hρ.isSemisimple, hc.isOpenMap.comp hρ.isOpenMap, fun U hU ↦ ?_⟩
  refine (eventually_mostFrobenii_of_isOpenEmbedding hc
    (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ))
    (hρ.eventually_coeff_mem hU)).mono fun y hy x hx ↦ ?_
  rw [← FrobeniusDatum.place_map hσ' y]
  refine hy (y.map τ.symm σ.symm hσ') ?_ ?_ x ?_
  · rw [FrobeniusDatum.place_map, ← RingOfIntegers.mapRingEquiv_symm,
      ← HeightOneSpectrum.equivOfRingEquiv_symm,
      Equiv.apply_symm_apply]
  · rw [FrobeniusDatum.frob_map, ← RingEquiv.conjAbsoluteGaloisGroup_symm]
    exact c.apply_symm_apply _
  · rw [FrobeniusDatum.frob_map, ← hx, Function.comp_apply,
      ← RingEquiv.conjAbsoluteGaloisGroup_symm]
    exact (c.symm_apply_apply _).symm

end TauCeti.ContinuousRep.IsAttached
