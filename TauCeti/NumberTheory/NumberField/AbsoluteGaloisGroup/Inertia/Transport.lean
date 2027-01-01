/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
public import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
public import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
public import TauCeti.RingTheory.Valuation.Ramification.TameGenerator.Basic

/-!
# Transport of valuation subrings and tame generators along automorphisms

Let `E` be a number field, `τ` an automorphism of `E` and `c` a ring automorphism of an algebraic
extension `Ω` of `E` restricting to `τ`. For a prime `Q` of `integralClosure (𝓞 E) Ω`, the valuation
subring of `Ω` at `c(Q)` is the image under `c` of the one at `Q`. Conjugation by `c` carries a
tame generator at a place `A` of `Ω` above a finite place `v` to a tame generator at `c • A` above
`τ(v)`. For a CM field and a lift `c` of complex conjugation, `τ(v)` is `conj v`
(`IsDedekindDomain.HeightOneSpectrum.coe_equivOfRingEquiv_complexConj`).

## Main results

* `RingEquiv.valuationSubringAtPrime_eq_smul`: the valuation subring at `c(Q)` is `c` applied to the
  one at `Q`.
* `ValuationSubring.IsTameGeneratorAt.algAutCongr`: if `γ` is a tame generator at `A` above `v`,
  then `c γ c⁻¹` is one at `c • A` above `τ(v)`.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC), `src/New/Congruences/Selmer/Mirror.lean`:
`New.Selmer.isTameGeneratorFor_conjGal_inv`, which conjugates a tame generator by complex
conjugation. Here valuation subrings and tame generators are transported along any automorphism
`τ` of `E`.
-/

public section

open IsDedekindDomain NumberField
open scoped Pointwise

variable {E : Type*} [Field E] [NumberField E] {Ω : Type*} [Field Ω] [Algebra E Ω]
  {τ : E ≃+* E}

namespace RingEquiv

/-- The valuation subring of `Ω` at `Q' = c(Q)` is `c` applied to the valuation subring at `Q`. -/
theorem valuationSubringAtPrime_eq_smul [Algebra.IsAlgebraic E Ω] (c : Ω ≃+* Ω)
    {Q Q' : Ideal (integralClosure (𝓞 E) Ω)} [Q.IsPrime] [Q'.IsPrime]
    (hQQ' : Q' = Q.map (c.integralClosureRingEquiv (𝓞 E) (𝓞 E))) :
    Q'.valuationSubringAtPrime Ω = c • Q.valuationSubringAtPrime Ω := by
  subst hQQ'
  exact (Ideal.isCenteredAt_valuationSubringAtPrime.ringEquiv_smul (c := c)
    (τ := c.integralClosureRingEquiv (𝓞 E) (𝓞 E))
    (fun x ↦ (c.coe_integralClosureRingEquiv (𝓞 E) (𝓞 E) x).symm)).eq_valuationSubringAtPrime.symm

end RingEquiv

/-- **Tame generators along an automorphism.** Let `c` restrict to `τ` on `E`. If `γ` is a tame
generator at a place `A` of `Ω` above `v`, then `c γ c⁻¹` is a tame generator at `c • A` above
`τ(v)`. -/
theorem ValuationSubring.IsTameGeneratorAt.algAutCongr {c : Ω ≃+* Ω}
    (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (τ x)) {v : HeightOneSpectrum (𝓞 E)}
    {A : ValuationSubring Ω} {γ : Ω ≃ₐ[E] Ω} (hγ : A.IsTameGeneratorAt v γ) :
    (c • A).IsTameGeneratorAt (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) v)
      (τ.algAutCongr c hc γ) :=
  hγ.of_semiconj hc (τ.valuation_equivOfRingEquiv v) (τ.semiconj_algAutCongr c hc γ)
