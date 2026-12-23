/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.EvenOddCocycles
import TauCeti.Algebra.Ring.Units
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.RingTheory.Ideal.Quotient.Operations

/-!
# Values of even cocycles at products with conjugates

Let `E` be a CM field inside `Ω`, `c` a ring automorphism of `Ω` restricting to the complex
conjugation of `E`, and `σ = (g ↦ c g c⁻¹)` the induced automorphism of `Gal(Ω/E)`. An even
cocycle `z` in `(O/ℓ^ν)(−e)` (`TauCeti.GaloisRep.evenCocycles`) takes the value `2 • z g` at
`δ ^ ℓ ^ ν * (g * σ g * (u / σ u))` when `δ` and `g` have trivial cyclotomic character and that of
`u` is `1` modulo `ℓ ^ ν`. Frobenius elements near this point then read the even cocycles at `g`.

## Main results

* `TauCeti.GaloisRep.tateTwistChar_smul_eq_self`: an element whose cyclotomic character is `1`
  modulo `ℓ ^ ν` acts trivially on `(O/ℓ^ν)(−e)`.
* `TauCeti.GaloisRep.apply_pow_mul_mul_div_eq_two_nsmul`: the value `2 • z g`.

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

omit [NumberField E] [IsCMField E] in
/-- If the cyclotomic character of `u` is `1` modulo `ℓ ^ ν`, then `u` acts trivially on
`(O/ℓ^ν)(−e)`. -/
theorem tateTwistChar_smul_eq_self {u : Ω ≃ₐ[E] Ω}
    (hu : (ℓ : ℤ_[ℓ]) ^ ν ∣ (cyclotomicCharacter Ω ℓ u.toRingEquiv : ℤ_[ℓ]) - 1)
    (x : O ⧸ Ideal.span {(ℓ : O) ^ ν}) : tateTwistChar ℓ E Ω O e u • x = x := by
  have hkill : (ℓ : ℤ_[ℓ]) ^ ν • x = 0 := Ideal.Quotient.smul_eq_zero_of_algebraMap_mem (by simp) x
  have hpow :
      (ℓ : ℤ_[ℓ]) ^ ν ∣ ((cyclotomicCharacter Ω ℓ u.toRingEquiv ^ e : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 := by
    simpa [Units.val_pow_eq_pow_val] using hu.trans (sub_dvd_pow_sub_pow _ 1 e)
  obtain ⟨d, hd⟩ := Units.dvd_val_inv_sub_one_iff.mpr hpow
  have hsub : (↑(cyclotomicCharacter Ω ℓ u.toRingEquiv ^ e)⁻¹ : ℤ_[ℓ]) • x - x =
      (d * (ℓ : ℤ_[ℓ]) ^ ν) • x := by
    rw [mul_comm d, ← hd, sub_smul, one_smul]
  rw [tateTwistChar_apply, algebraMap_smul, inv_pow, ← sub_eq_zero, hsub, mul_smul, hkill,
    smul_zero]

include hc in
/-- **Even cocycles at the elements used to choose triangle primes.** Let `σ` be conjugation by
`c` on `Gal(Ω/E)`, let `δ` and `g` have trivial cyclotomic character and let the cyclotomic
character of `u` be `1` modulo `ℓ ^ ν`. Then an even cocycle `z` in `(O/ℓ^ν)(−e)` has
`z (δ ^ ℓ ^ ν * (g * σ g * (u / σ u))) = 2 • z g`. -/
theorem apply_pow_mul_mul_div_eq_two_nsmul (hz : z ∈ evenCocycles ℓ hc O e ν S)
    {δ g u : Ω ≃ₐ[E] Ω} (hδ : cyclotomicCharacter Ω ℓ δ.toRingEquiv = 1)
    (hg : cyclotomicCharacter Ω ℓ g.toRingEquiv = 1)
    (hu : (ℓ : ℤ_[ℓ]) ^ ν ∣ (cyclotomicCharacter Ω ℓ u.toRingEquiv : ℤ_[ℓ]) - 1) :
    z (δ ^ ℓ ^ ν * (g * (complexConj E).toRingEquiv.algAutCongr c hc g *
      (u / (complexConj E).toRingEquiv.algAutCongr c hc u))) = 2 • z g := by
  obtain ⟨-, hcoc, -, -, hconj⟩ := (mem_evenCocycles_iff hc).1 hz
  set σ := (complexConj E).toRingEquiv.algAutCongr c hc
  have h_triv {a : Ω ≃ₐ[E] Ω} (ha : cyclotomicCharacter Ω ℓ a.toRingEquiv = 1)
      (x : O ⧸ Ideal.span {(ℓ : O) ^ ν}) : tateTwistChar ℓ E Ω O e a • x = x := by
    simp [tateTwistChar_apply, ha]
  have h_one : z 1 = 0 := by
    have h := hcoc 1 1
    rw [mul_one, map_one, one_smul] at h
    simpa using h
  have h_pow (n : ℕ) : z (δ ^ n) = n • z δ := by
    induction n with
    | zero => simp [h_one]
    | succ n ih =>
      rw [pow_succ, hcoc, ih, h_triv (by simp [map_pow, hδ]), succ_nsmul]
  have h_kill : (ℓ ^ ν) • z δ = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Nat.cast_pow]
    exact Ideal.Quotient.smul_eq_zero_of_algebraMap_mem (by simp) _
  have hσu : (ℓ : ℤ_[ℓ]) ^ ν ∣ (cyclotomicCharacter Ω ℓ (σ u).toRingEquiv : ℤ_[ℓ]) - 1 := by
    rwa [TauCeti.cyclotomicCharacter_algAutCongr]
  have h_inv : z (σ u)⁻¹ = -z u := by
    have := hcoc (σ u) (σ u)⁻¹
    rw [mul_inv_cancel, h_one, tateTwistChar_smul_eq_self hσu, hconj] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have hσg : cyclotomicCharacter Ω ℓ (σ g).toRingEquiv = 1 := by
    rw [TauCeti.cyclotomicCharacter_algAutCongr, hg]
  -- the product of automorphisms is their composition in the other order
  have hgσg : cyclotomicCharacter Ω ℓ (g * σ g).toRingEquiv = 1 := by
    rw [show (g * σ g).toRingEquiv = g.toRingEquiv * (σ g).toRingEquiv from rfl, map_mul, hg,
      hσg, mul_one]
  rw [hcoc, h_pow, h_kill, zero_add, h_triv (by simp [map_pow, hδ]), hcoc, hcoc,
    h_triv hg, hconj, h_triv hgσg, div_eq_mul_inv, hcoc,
    tateTwistChar_smul_eq_self hu, h_inv, add_neg_cancel, add_zero, two_nsmul]

end TauCeti.GaloisRep
