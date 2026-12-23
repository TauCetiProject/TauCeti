/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Inverse
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
# The cyclotomic character at Frobenius data

Let `F` be a field of characteristic zero and `ℓ` a prime. At a Frobenius datum `(w, Q, s)` of `F`
whose place `w` does not lie over `ℓ`, the arithmetic Frobenius `s⁻¹` raises every `ℓ`-power root
of unity to the power `q_w = #(𝓞 F ⧸ w)`, since such roots are integral and `ℓ` is a unit modulo
`Q`; so the `ℓ`-adic cyclotomic character takes the value `q_w` at `s⁻¹`. For a number field the
places over `ℓ` are finitely many, so this holds along the filter of most Frobenius data, and the
inverse cyclotomic character takes the value `q_w` at the geometric Frobenius `s`.

## Main results

* `TauCeti.GaloisRep.FrobeniusDatum.coe_localCyclotomicCharacter_inv_frob`: the cyclotomic
  character at `s⁻¹` is `q_w` when `w ∤ ℓ`.
* `TauCeti.GaloisRep.FrobeniusDatum.eventually_natCast_notMem_place`: most Frobenius data of a
  number field lie over places prime to `ℓ`.
* `TauCeti.GaloisRep.FrobeniusDatum.eventually_inverseCyclotomicCharacter_frob`: the inverse
  cyclotomic character at most Frobenius data of a number field is `q_w`.

## Provenance

Adapted from `New.Selmer.cyclotomicInv_frob` in
`src/New/Congruences/GaloisRepresentations/LocalData.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`), there for the CM
field of the data and the character `cyclotomicInv`, here for any field of characteristic zero and
Tau Ceti's `localCyclotomicCharacter` and `inverseCyclotomicCharacter`.
-/

public section

open NumberField IsDedekindDomain Filter

namespace TauCeti.GaloisRep.FrobeniusDatum

variable {F : Type*} [Field F] {ℓ : ℕ} [Fact ℓ.Prime]

/-- **The cyclotomic character at a Frobenius datum.** If the place `w` of a Frobenius datum
`(w, Q, s)` does not lie over `ℓ`, the `ℓ`-adic cyclotomic character takes the value `q_w` at the
arithmetic Frobenius `s⁻¹`. -/
theorem coe_localCyclotomicCharacter_inv_frob [CharZero F] (y : FrobeniusDatum F)
    (hy : (ℓ : 𝓞 F) ∉ y.place.asIdeal) :
    (localCyclotomicCharacter ℓ F y.frob⁻¹ : ℤ_[ℓ]) = Nat.card (𝓞 F ⧸ y.place.asIdeal) := by
  rw [localCyclotomicCharacter_apply]
  refine coe_cyclotomicCharacter_eq_natCast ℓ fun n t ht ↦ ?_
  -- `t` is a root of `X ^ ℓ ^ n - 1`, so it lies in the integral closure `O` of `𝓞 F`.
  have hint : IsIntegral (𝓞 F) t := ⟨_, Polynomial.monic_X_pow_sub_C 1
    (pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero), by simp [ht]⟩
  set t' : integralClosure (𝓞 F) (AlgebraicClosure F) := ⟨t, hint⟩
  have ht' : t' ^ ℓ ^ n = 1 := Subtype.ext (by simp [t', ht])
  -- `ℓ ^ n` is a unit modulo `Q`, since `Q` lies over `w ∌ ℓ`.
  have hℓ : ((ℓ ^ n : ℕ) : integralClosure (𝓞 F) (AlgebraicClosure F)) ∉ y.primeAbove := by
    intro h
    rw [Nat.cast_pow] at h
    have h' := y.isMaximal_primeAbove.isPrime.mem_of_pow_mem n h
    refine hy ?_
    rw [← y.under_primeAbove, Ideal.under, Ideal.mem_comap, map_natCast]
    exact h'
  have h := y.isArithFrobAtIntegralPrime_inv_frob.apply_of_pow_eq_one ht' hℓ
  rw [y.under_primeAbove] at h
  have h' := congrArg Subtype.val h
  simp only [t', MulSemiringAction.toAlgHom_apply] at h'
  exact h'

/-- The places of a number field over `ℓ` are finitely many, so most Frobenius data lie over
places prime to `ℓ`. -/
theorem eventually_natCast_notMem_place [NumberField F] :
    ∀ᶠ y in mostFrobenii F, (ℓ : 𝓞 F) ∉ y.place.asIdeal := by
  refine eventually_mostFrobenii (R := fun w ↦ (ℓ : 𝓞 F) ∉ w.asIdeal) ?_
  have hℓ : Ideal.span {(ℓ : 𝓞 F)} ≠ 0 := by
    rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  refine ((Ideal.finite_factors hℓ).subset fun w hw ↦ ?_)
  rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
  simpa using hw

/-- **The inverse cyclotomic character at most Frobenius data** of a number field is `q_w`. -/
theorem eventually_inverseCyclotomicCharacter_frob [NumberField F] {K : Type*} [Semiring K]
    (ι : ℚ_[ℓ] →+* K) :
    ∀ᶠ y in mostFrobenii F,
      inverseCyclotomicCharacter (ℓ := ℓ) ⊤ ι ⟨y.frob, Subgroup.mem_top _⟩ =
        Nat.card (𝓞 F ⧸ y.place.asIdeal) := by
  filter_upwards [eventually_natCast_notMem_place (ℓ := ℓ)] with y hy
  have h := coe_localCyclotomicCharacter_inv_frob y hy
  rw [map_inv, localCyclotomicCharacter_apply] at h
  simp [h]

end TauCeti.GaloisRep.FrobeniusDatum
