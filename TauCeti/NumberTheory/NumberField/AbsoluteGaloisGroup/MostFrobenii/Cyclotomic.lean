/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Inverse
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Basic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cyclotomic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic

/-!
# The cyclotomic character at Frobenius data

Let `F` be a field of characteristic zero and `ℓ` a prime. At a Frobenius datum `(w, Q, s)` of `F`
whose place `w` does not lie over `ℓ`, the arithmetic Frobenius `s⁻¹` at `Q` raises every
`ℓ`-power root of unity to the power `q_w = #(𝓞 F ⧸ w)`
(`TauCeti.GaloisRep.coe_localCyclotomicCharacter_eq_natCard`), so the `ℓ`-adic cyclotomic
character takes the value `q_w` at `s⁻¹`. For a number field most Frobenius data lie over places
prime to `ℓ` (`TauCeti.GaloisRep.eventually_notMem_place`), so the inverse cyclotomic character
takes the value `q_w` at the geometric Frobenius `s` of most Frobenius data.

## Main results

* `TauCeti.GaloisRep.FrobeniusDatum.coe_localCyclotomicCharacter_inv_frob`: the cyclotomic
  character at `s⁻¹` is `q_w` when `w ∤ ℓ`.
* `TauCeti.GaloisRep.FrobeniusDatum.localCyclotomicCharacter_frob_eq_of_place_eq`: the cyclotomic
  character at `s` depends only on `w` when `w ∤ ℓ`.
* `RingHom.eventually_inverseCyclotomicCharacter_frob`: the inverse cyclotomic character, with
  values in `K` through `ι : ℚ_ℓ →+* K`, is `q_w` at most Frobenius data of a number field.

## Provenance

Adapted from `New.Selmer.cyclotomicInv_frob` in
`src/New/Congruences/GaloisRepresentations/LocalData.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`), there for the CM
field of the data and the character `cyclotomicInv`, here for any field of characteristic zero and
Tau Ceti's `localCyclotomicCharacter` and `inverseCyclotomicCharacter`.
-/

public section

open NumberField IsDedekindDomain Filter TauCeti TauCeti.GaloisRep

namespace TauCeti.GaloisRep.FrobeniusDatum

variable {F : Type*} [Field F] {ℓ : ℕ} [Fact ℓ.Prime]

/-- **The cyclotomic character at a Frobenius datum.** If the place `w` of a Frobenius datum
`(w, Q, s)` does not lie over `ℓ`, the `ℓ`-adic cyclotomic character takes the value `q_w` at the
arithmetic Frobenius `s⁻¹`. -/
theorem coe_localCyclotomicCharacter_inv_frob [CharZero F] (y : FrobeniusDatum F)
    (hy : (ℓ : 𝓞 F) ∉ y.place.asIdeal) :
    (localCyclotomicCharacter ℓ F y.frob⁻¹ : ℤ_[ℓ]) = Nat.card (𝓞 F ⧸ y.place.asIdeal) := by
  -- `ℓ` is a unit modulo `Q`, since `Q` lies over `w ∌ ℓ`.
  have hℓ : (ℓ : integralClosure (𝓞 F) (AlgebraicClosure F)) ∉ y.primeAbove := by
    rwa [← map_natCast (algebraMap (𝓞 F) _), ← Ideal.mem_comap, ← Ideal.under_def,
      y.under_primeAbove]
  have := y.isMaximal_primeAbove.isPrime
  rw [coe_localCyclotomicCharacter_eq_natCard ℓ y.isArithFrobAtIntegralPrime_inv_frob hℓ,
    y.under_primeAbove]

/-- The `ℓ`-adic cyclotomic character takes the same value at the geometric Frobenii of two
Frobenius data with the same place, if this place does not lie over `ℓ`. -/
theorem localCyclotomicCharacter_frob_eq_of_place_eq {y z : FrobeniusDatum F}
    (hy : (ℓ : 𝓞 F) ∉ y.place.asIdeal) (h : y.place = z.place) :
    localCyclotomicCharacter ℓ F y.frob = localCyclotomicCharacter ℓ F z.frob := by
  have : CharZero F := NumberField.RingOfIntegers.charZero_of_heightOneSpectrum y.place
  rw [← inv_inj, ← map_inv, ← map_inv, Units.ext_iff, y.coe_localCyclotomicCharacter_inv_frob hy,
    z.coe_localCyclotomicCharacter_inv_frob (h ▸ hy), h]

end TauCeti.GaloisRep.FrobeniusDatum

/-- **The inverse cyclotomic character at most Frobenius data** of a number field is `q_w`. -/
theorem RingHom.eventually_inverseCyclotomicCharacter_frob {F : Type*} [Field F] [NumberField F]
    {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [Semiring K] (ι : ℚ_[ℓ] →+* K) :
    ∀ᶠ y in mostFrobenii F,
      TauCeti.inverseCyclotomicCharacter (ℓ := ℓ) ⊤ ι ⟨y.frob, Subgroup.mem_top _⟩ =
        Nat.card (𝓞 F ⧸ y.place.asIdeal) := by
  filter_upwards [eventually_notMem_place
    (by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero : (ℓ : 𝓞 F) ≠ 0)] with y hy
  have h := y.coe_localCyclotomicCharacter_inv_frob hy
  rw [map_inv, localCyclotomicCharacter_apply] at h
  simp [h]
