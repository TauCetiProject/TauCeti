/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.RootQuotient

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Coprime.Basic

/-!
# One-sided norm roots and local root-quotient evaluation

This file isolates the algebraic core of one-sided norm roots for `Polynomial.IsRootQuotient`
(`a * star (aeval γ z) = aeval γ z`):

* Localizing a root quotient at a place where the conjugate evaluation of `z` is `1` recovers
  `ev a = aeval (ev γ) (z.map φ)`.
* Coprimality of `P` with a twisted norm `N_σ(z)` descends to `IsCoprime P z`, which forces
  `aeval x z` to be a unit whenever `aeval x P = 0`.
* When `aeval γ z` evaluates to `γ` on a one-sided set `T` (disjoint from its conjugate `conj '' T`)
  and to `1` off `T`, the idempotent cut `1 + e * (γ - 1)` supported on `T ∪ conj '' T` is a root
  quotient of `z` at `γ`.

## Main results

* `TauCeti.map_eq_aeval_map_of_isRootQuotient` and
  `TauCeti.map_eq_aeval_map_of_isRootQuotient_smul`: local evaluation of a root quotient on the
  one-sided support.
* `TauCeti.isCoprime_of_isCoprime_twistedNorm` and `TauCeti.isUnit_aeval_of_isCoprime`:
  coprimality descent from twisted norms and invertibility of `aeval x z`.
* `TauCeti.aeval_eq_self_of_dvd_sub_X`: deduces `aeval x w = x` from `aeval x P = 0` and
  `P ∣ w - X`.
* `TauCeti.isRootQuotient_of_one_side_eval`: proves
  `Polynomial.IsRootQuotient z γ (1 + e * (γ - 1))` from one-sided componentwise evaluations.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/GaloisRep/BaseChange/StepMatchingPairs.lean` (`New.IsStep.isNormRoot_of_one_side`).
-/

public section

namespace TauCeti

open Polynomial

/-- If `a` is a root quotient of `z` at `γ` and `ev : A →+* B` maps `star (aeval γ z)` to `1`,
then `ev a = aeval (ev γ) (z.map φ)` along any compatible scalar map `φ : R →+* S`. -/
theorem map_eq_aeval_map_of_isRootQuotient {R S A B : Type*} [CommSemiring R]
    [CommSemiring S] [Semiring A] [Semiring B] [Algebra R A] [Algebra S B] [StarRing A]
    {φ : R →+* S} {ev : A →+* B} (hφ : (algebraMap S B).comp φ = ev.comp (algebraMap R A))
    {z : R[X]} {γ a : A} (ha : IsRootQuotient z γ a) (hstar : ev (star (aeval γ z)) = 1) :
    ev a = aeval (ev γ) (z.map φ) := by
  have h := congrArg ev (isRootQuotient_iff.mp ha)
  rw [map_mul, hstar, mul_one, map_aeval_eq_aeval_map hφ] at h
  exact h

/-- One-sided localization of a root quotient for a scaled polynomial `e • z`: if `φ e = 1` and
`ev (star (aeval γ (e • z))) = 1`, then `ev a = aeval (ev γ) (z.map φ)`. -/
theorem map_eq_aeval_map_of_isRootQuotient_smul {R S A B : Type*} [CommSemiring R]
    [CommSemiring S] [Semiring A] [Semiring B] [Algebra R A] [Algebra S B] [StarRing A]
    {φ : R →+* S} {ev : A →+* B} (hφ : (algebraMap S B).comp φ = ev.comp (algebraMap R A))
    {e : R} (he : φ e = 1) {z : R[X]} {γ a : A} (ha : IsRootQuotient (e • z) γ a)
    (hstar : ev (star (aeval γ (e • z))) = 1) :
    ev a = aeval (ev γ) (z.map φ) := by
  rw [map_eq_aeval_map_of_isRootQuotient hφ ha hstar, smul_eq_C_mul, Polynomial.map_mul,
    Polynomial.map_C, he, map_one, one_mul]

/-- Coprimality with a twisted norm of positive length descends to the initial factor `z`. -/
theorem isCoprime_of_isCoprime_twistedNorm {R : Type*} [CommSemiring R] {σ : R →+* R} {p : ℕ}
    (hp : 0 < p) {P z : R[X]}
    (h : IsCoprime P (MonoidHom.twistedNorm (mapRingHom σ : R[X] →* R[X]) p z)) :
    IsCoprime P z := by
  rw [MonoidHom.twistedNorm_ringHom_eq_prod_pow] at h
  have h0 := h.of_prod_right 0 (Finset.mem_range.mpr hp)
  rw [pow_zero] at h0
  exact h0

/-- If `P` and `z` are coprime in `R[X]` and `aeval x P = 0` in an `R`-algebra `A`, then
`aeval x z` is a unit of `A`. -/
theorem isUnit_aeval_of_isCoprime {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {P z : R[X]} {x : A} (hcop : IsCoprime P z) (hx : aeval x P = 0) : IsUnit (aeval x z) := by
  obtain ⟨c, b, hcb⟩ := hcop
  have h1 : aeval x b * aeval x z = 1 := by
    simpa only [map_add, map_mul, map_one, hx, mul_zero, zero_add] using congrArg (aeval x) hcb
  have h2 : aeval x z * aeval x b = 1 := by
    rw [← map_mul, mul_comm z b, map_mul]
    exact h1
  exact ⟨⟨aeval x z, aeval x b, h2, h1⟩, rfl⟩

/-- If `aeval x P = 0` and `P ∣ w - X`, then `aeval x w = x`. -/
theorem aeval_eq_self_of_dvd_sub_X {S B : Type*} [CommRing S] [Ring B] [Algebra S B]
    {P w : S[X]} {x : B} (hx : aeval x P = 0) (hdvd : P ∣ w - X) : aeval x w = x := by
  obtain ⟨q, hq⟩ := hdvd
  rw [eq_add_of_sub_eq hq, map_add, map_mul, hx, zero_mul, zero_add, aeval_X]

/-- **One-sided norm-root verification.** Suppose `ev : ∀ i, A →+* B i` is jointly injective,
`T` is disjoint from its conjugate `conj '' T`, `aeval γ z` evaluates to `γ` on `T` and `1` off `T`,
and `star (aeval γ z)` evaluates to `star γ` when `conj i ∈ T` and `1` otherwise. Then for any
element `e` evaluating to `1` on `T ∪ conj '' T` and `0` elsewhere, the cut `1 + e * (γ - 1)` is a
root quotient of `z` at `γ`. -/
theorem isRootQuotient_of_one_side_eval {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    [StarRing A] {ι : Type*} {B : ι → Type*} [∀ i, Ring (B i)] (ev : ∀ i, A →+* B i)
    (hext : ∀ x y : A, (∀ i, ev i x = ev i y) → x = y) {T : Set ι} {conj : ι → ι}
    (hT : ∀ i ∈ T, conj i ∉ T) {z : R[X]} {γ : unitary A} {e : A}
    (he_T : ∀ i, i ∈ T ∨ conj i ∈ T → ev i e = 1)
    (he_off : ∀ i, i ∉ T → conj i ∉ T → ev i e = 0)
    (hz_T : ∀ i ∈ T, ev i (aeval (γ : A) z) = ev i (γ : A))
    (hz_off : ∀ i ∉ T, ev i (aeval (γ : A) z) = 1)
    (hstar_T : ∀ i, conj i ∈ T → ev i (star (aeval (γ : A) z)) = ev i (star (γ : A)))
    (hstar_off : ∀ i, conj i ∉ T → ev i (star (aeval (γ : A) z)) = 1) :
    IsRootQuotient z (γ : A) (1 + e * ((γ : A) - 1)) := by
  rw [isRootQuotient_iff]
  refine hext _ _ fun i ↦ ?_
  by_cases hi : i ∈ T
  · rw [map_mul, map_add, map_mul, map_one, map_sub, map_one, he_T i (.inl hi),
      hstar_off i (hT i hi), hz_T i hi, one_mul, add_sub_cancel, mul_one]
  · by_cases hci : conj i ∈ T
    · rw [map_mul, map_add, map_mul, map_one, map_sub, map_one, he_T i (.inr hci),
        hstar_T i hci, hz_off i hi, one_mul, add_sub_cancel, ← map_mul,
        (Unitary.mem_iff.mp γ.property).right, map_one]
    · rw [map_mul, map_add, map_mul, map_one, he_off i hi hci, hstar_off i hci, hz_off i hi,
        zero_mul, add_zero, mul_one]

end TauCeti
