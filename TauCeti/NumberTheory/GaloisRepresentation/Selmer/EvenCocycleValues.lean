/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.EvenOddCocycles
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.RingTheory.Ideal.Quotient.Operations

/-!
# Values of even cocycles at products with conjugates

Let `E` be a CM field inside `Ω`, `c` a ring automorphism of `Ω` restricting to the complex
conjugation of `E`, and `σ = (g ↦ c g c⁻¹)` the induced automorphism of `Gal(Ω/E)`. An even
cocycle `z` in `(O/ℓ^ν)(−e)` (`TauCeti.GaloisRep.evenCocycles`) takes the value `2 • z g` at
`δ ^ ℓ ^ ν * (g * σ g * (u / σ u))` when the cyclotomic characters of `δ`, `g` and `u` are `1`
modulo `ℓ ^ ν`. Frobenius elements near this point then read the even cocycles at `g`; this is
how the primes of a prime triangle (`TauCeti.GaloisRep.IsPrimeTriangle`) are chosen.

## Main results

* `TauCeti.GaloisRep.apply_pow_mul_mul_div_eq_two_nsmul_of_mem_evenCocycles`: the value `2 • z g`.

## References

This follows `New.Selmer.additive_apply_pow_mul_conj` and
`New.Selmer.evenClasses_eventually_eq_two_nsmul` in
`src/New/Congruences/FirstOrder/TrianglePrimes.lean`, folder `grh` of
leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0, descended from
https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField

namespace TauCeti.GaloisRep

variable {ℓ : ℕ} [Fact ℓ.Prime] {E Ω : Type*} [Field E] [NumberField E] [IsCMField E] [Field Ω]
  [Algebra E Ω] [∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)] {c : Ω ≃+* Ω}
  (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (complexConj E x))
  {O : Type*} [CommRing O] [Algebra ℤ_[ℓ] O] {e ν : ℕ} {S : Set (HeightOneSpectrum (𝓞 E))}
  {z : (Ω ≃ₐ[E] Ω) → O ⧸ Ideal.span {(ℓ : O) ^ ν}}

include hc in
/-- **Even cocycles at products with conjugates.** Let `σ` be conjugation by `c` on `Gal(Ω/E)`
and let the cyclotomic characters of `δ`, `g` and `u` be `1` modulo `ℓ ^ ν`. Then an even cocycle
`z` in `(O/ℓ^ν)(−e)` has `z (δ ^ ℓ ^ ν * (g * σ g * (u / σ u))) = 2 • z g`. -/
theorem apply_pow_mul_mul_div_eq_two_nsmul_of_mem_evenCocycles
    (hz : z ∈ evenCocycles ℓ hc O e ν S) {δ g u : Ω ≃ₐ[E] Ω}
    (hδ : (ℓ : ℤ_[ℓ]) ^ ν ∣ (cyclotomicCharacter Ω ℓ δ.toRingEquiv : ℤ_[ℓ]) - 1)
    (hg : (ℓ : ℤ_[ℓ]) ^ ν ∣ (cyclotomicCharacter Ω ℓ g.toRingEquiv : ℤ_[ℓ]) - 1)
    (hu : (ℓ : ℤ_[ℓ]) ^ ν ∣ (cyclotomicCharacter Ω ℓ u.toRingEquiv : ℤ_[ℓ]) - 1) :
    z (δ ^ ℓ ^ ν * (g * (complexConj E).toRingEquiv.algAutCongr c hc g *
      (u / (complexConj E).toRingEquiv.algAutCongr c hc u))) = 2 • z g := by
  obtain ⟨-, hcoc, -, -, hconj⟩ := (mem_evenCocycles_iff hc).1 hz
  set σ := (complexConj E).toRingEquiv.algAutCongr c hc
  have hδ' (n : ℕ) (x : O ⧸ Ideal.span {(ℓ : O) ^ ν}) :
      tateTwistChar ℓ E Ω O e (δ ^ n) • x = x := by
    induction n with
    | zero => rw [pow_zero, map_one, one_smul]
    | succ n ih => rw [pow_succ, map_mul, mul_smul, tateTwistChar_smul_eq_self hδ, ih]
  have h_one : z 1 = 0 := by
    have h := hcoc 1 1
    rw [mul_one, map_one, one_smul] at h
    simpa using h
  have h_pow (n : ℕ) : z (δ ^ n) = n • z δ := by
    induction n with
    | zero => simp [h_one]
    | succ n ih => rw [pow_succ, hcoc, ih, hδ', succ_nsmul]
  have h_kill : (ℓ ^ ν) • z δ = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Nat.cast_pow]
    exact Ideal.Quotient.smul_eq_zero_of_algebraMap_mem (by simp) _
  have hσ {a : Ω ≃ₐ[E] Ω}
      (ha : (ℓ : ℤ_[ℓ]) ^ ν ∣ (cyclotomicCharacter Ω ℓ a.toRingEquiv : ℤ_[ℓ]) - 1) :
      (ℓ : ℤ_[ℓ]) ^ ν ∣ (cyclotomicCharacter Ω ℓ (σ a).toRingEquiv : ℤ_[ℓ]) - 1 := by
    rwa [TauCeti.cyclotomicCharacter_algAutCongr]
  have h_inv : z (σ u)⁻¹ = -z u := by
    rw [apply_inv_eq_neg_of_mem_cocycleSelmerModule ((evenCocycles_def hc).le hz)
      fun _ ↦ tateTwistChar_smul_eq_self (hσ hu) _, hconj]
  rw [hcoc, h_pow, h_kill, zero_add, hδ', hcoc, hcoc, tateTwistChar_smul_eq_self hg, hconj,
    map_mul, mul_smul, tateTwistChar_smul_eq_self (hσ hg), tateTwistChar_smul_eq_self hg,
    div_eq_mul_inv, hcoc, tateTwistChar_smul_eq_self hu, h_inv, add_neg_cancel, add_zero,
    two_nsmul]

end TauCeti.GaloisRep
