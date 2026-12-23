/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
public import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
public import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
public import TauCeti.RingTheory.Valuation.Ramification.TameGenerator.Basic

/-!
# Transport of primes, tame generators and inertia along automorphisms

Let `E` be a number field, `τ` an automorphism of `E` and `c` a ring automorphism of a field `Ω`
over `E` restricting to `τ`. For a prime `Q` of `O = integralClosure (𝓞 E) Ω` over a finite place
`v`, the prime `c(Q)` lies over `τ(v)`, and the valuation subring of `Ω` at `c(Q)` is the image
under `c` of the one at `Q`. Conjugation by `c` then carries tame generators at `Q` to tame
generators at `c(Q)`, and the inertia above a set `X` of finite places into the inertia above
`τ(X)`. For a CM field and a lift `c` of complex conjugation, `τ(v)` is `conj v`
(`IsDedekindDomain.HeightOneSpectrum.coe_equivOfRingEquiv_complexConj`).

## Main results

* `RingEquiv.liesOver_map_integralClosureRingEquiv`: `c(Q)` lies over `τ(v)`.
* `RingEquiv.valuationSubringAtPrime_eq_smul`: the valuation subring at `c(Q)` is `c` applied to the
  one at `Q`.
* `ValuationSubring.IsTameGeneratorAt.algAutCongr`: if `γ` is a tame generator at `Q` above `v`,
  then `c γ c⁻¹` is one at `c(Q)` above `τ(v)`.
* `TauCeti.GaloisRep.algAutCongr_mem_inertiaAbove`: conjugation by `c` maps the inertia above `X`
  into the inertia above `τ(X)`.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC), `src/New/Congruences/Selmer/Mirror.lean`:
`New.Selmer.isTameGeneratorFor_conjGal_inv`, which conjugates a tame generator by complex
conjugation. Here primes, tame generators and inertia are transported along any automorphism `τ`
of `E`. The first three statements are the steps once made inside the proof of
`TauCeti.GaloisRep.exists_evalCoinvariants_eq_zero_iff_explicitRes1_eq_zero_of_eq_or_eq_conjPlace`,
which now uses them.
-/

@[expose] public section

open IsDedekindDomain NumberField
open scoped Pointwise

variable {E : Type*} [Field E] {Ω : Type*} [Field Ω] [Algebra E Ω] {c : Ω ≃+* Ω} {τ : E ≃+* E}

namespace RingEquiv

/-- If `c` restricts to `τ` on `E` and `Q` lies over `v`, then `c(Q)` lies over `τ(v)`. -/
theorem liesOver_map_integralClosureRingEquiv
    (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (τ x)) (Q : Ideal (integralClosure (𝓞 E) Ω))
    {v : HeightOneSpectrum (𝓞 E)} [Q.LiesOver v.asIdeal] :
    (Q.map (c.integralClosureRingEquiv E).toRingHom).LiesOver
      (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) v).asIdeal := by
  refine (Ideal.liesOver_iff _ _).mpr ?_
  rw [under_map_integralClosureRingEquiv hc Q, ← Ideal.over_def Q v.asIdeal,
    ← HeightOneSpectrum.asIdeal_equivOfRingEquiv]

end RingEquiv

section AlgebraicClosure

variable {F : Type} [Field F] [NumberField F] {c : AlgebraicClosure F ≃+* AlgebraicClosure F}
  {τ : F ≃+* F}

namespace RingEquiv

/-- The valuation subring of `Ω` at `Q' = c(Q)` is `c` applied to the valuation subring at `Q`. -/
theorem valuationSubringAtPrime_eq_smul (c : AlgebraicClosure F ≃+* AlgebraicClosure F)
    {Q Q' : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} [Q.IsPrime] [Q'.IsPrime]
    (hQQ' : Q' = Q.map (c.integralClosureRingEquiv F).toRingHom) :
    Q'.valuationSubringAtPrime (AlgebraicClosure F) =
      c • Q.valuationSubringAtPrime (AlgebraicClosure F) := by
  subst hQQ'
  exact (Ideal.isCenteredAt_valuationSubringAtPrime.ringEquiv_smul (c := c)
    (τ := c.integralClosureRingEquiv F)
    (fun x ↦ (c.coe_integralClosureRingEquiv F x).symm)).eq_valuationSubringAtPrime.symm

end RingEquiv

/-- **Tame generators along an automorphism.** Let `c` restrict to `τ` on `E`. If `γ` is a tame
generator at the prime `Q` above `v`, then `c γ c⁻¹` is a tame generator at `Q' = c(Q)` above
`τ(v)`. -/
theorem ValuationSubring.IsTameGeneratorAt.algAutCongr
    (hc : ∀ x, c (algebraMap F (AlgebraicClosure F) x) = algebraMap F (AlgebraicClosure F) (τ x))
    {v : HeightOneSpectrum (𝓞 F)} {Q Q' : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))}
    [Q.IsPrime] [Q'.IsPrime] {γ : Gal(AlgebraicClosure F/F)}
    (hγ : (Q.valuationSubringAtPrime (AlgebraicClosure F)).IsTameGeneratorAt v γ)
    (hQQ' : Q' = Q.map (c.integralClosureRingEquiv F).toRingHom) :
    (Q'.valuationSubringAtPrime (AlgebraicClosure F)).IsTameGeneratorAt
      (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) v)
      (τ.algAutCongr c hc γ) := by
  rw [RingEquiv.valuationSubringAtPrime_eq_smul c hQQ']
  exact hγ.of_semiconj hc (τ.valuation_equivOfRingEquiv v) (τ.semiconj_algAutCongr c hc γ)

end AlgebraicClosure

namespace TauCeti.GaloisRep

/-- **Inertia along an automorphism.** If `c` restricts to `τ` on `E`, conjugation by `c` maps the
inertia above a set `X` of finite places into the inertia above `τ(X)`. -/
theorem algAutCongr_mem_inertiaAbove (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (τ x))
    {X : Set (HeightOneSpectrum (𝓞 E))} {g : Ω ≃ₐ[E] Ω} (hg : g ∈ inertiaAbove E Ω X) :
    τ.algAutCongr c hc g ∈
      inertiaAbove E Ω (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) '' X) :=
  mem_inertiaAbove_of_semiconj hc (Set.mapsTo_image _ _) (τ.semiconj_algAutCongr c hc g) hg

end TauCeti.GaloisRep
