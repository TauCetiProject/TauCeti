/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Field
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import TauCeti.Data.ZMod.DyadicOrder
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.WeilData
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable

/-!
# Finite places of the host field fixed by complex conjugation

Let `E = K(ζ)` be the host field of level `s`, with `K = ℚ(√−d)` and `ζ` a primitive root of
unity of order `q₁ = q₁(s)`, and let `w` be a finite place of `E` above the prime `p` with
`w.conjPlace = w`. Then `w` does not contain the norm `β_K * conj β_K = (d + 1) / 4` of the
trace-one integer `β_K = (1 + √−d) / 2` (`TauCeti.OneSidedBound.Parameters.hostTraceOne`), so
`p ∤ q₁`, `p` has a power that is `−1` modulo `q₁`, and `p ≡ −1 (mod 2 ^ (s + 1))`.

The first statement holds because `w` would contain both `β_K` and `conj β_K = 1 − β_K`. For the
others, conjugation fixes `w`, so it acts on the finite residue field `𝓞 E ⧸ w` as a power
`x ↦ x ^ p ^ n` of the Frobenius (`RingHom.exists_eq_iterateFrobenius`); on `ζ` this gives
`ζ ^ (p ^ n + 1) ≡ 1 (mod w)`, hence `q₁ ∣ p ^ n + 1` because `p ∤ q₁`. As `4 ∣ q₁`, the exponent
`n` is positive, and modulo `2 ^ (s + 1)` the only root of `−1` of positive degree is `−1`
(`ZMod.eq_neg_one_of_pow_eq_neg_one`). This argument needs no case distinction between ramified,
split and inert `p`. As `4 ∣ q₁`, the exponent `n` is moreover odd, so `(−p) ^ n = 1` modulo `q₁`
and the label `u(−p)` has odd order.

## Main results

* `TauCeti.OneSidedBound.Parameters.natCast_d_add_one_div_four_notMem_of_conjPlace_eq`: the
  integer `(d + 1) / 4 = β_K * conj β_K` is not in a conjugation-fixed place.
* `TauCeti.OneSidedBound.Parameters.not_dvd_q₁_of_conjPlace_eq`: no natural number in such a
  place, in particular not the prime below it, divides `q₁`.
* `TauCeti.OneSidedBound.Parameters.exists_q₁_dvd_pow_add_one_of_conjPlace_eq`: `q₁` divides
  `p ^ n + 1` for some `n`, where `p` is the prime below such a place.
* `TauCeti.OneSidedBound.Parameters.conjPlace_ne_of_even_orderOf_placeOfInt`: no place above `p`
  is fixed by conjugation if the label `u(−p)` has even order.
* `TauCeti.OneSidedBound.Parameters.natCast_eq_neg_one_of_conjPlace_eq`: that prime is `−1`
  modulo `2 ^ (s + 1)`.

## Provenance

* Adapted from `New.Parameters.betaKInE_mul_star_notMem_of_star_eq`,
  `New.Parameters.not_dvd_q₁_of_star_eq` and `New.Parameters.natCast_eq_neg_one_of_star_eq` in
  `New/Derivatives/Field/PrimeDecomposition.lean` of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit `72fead1` (Apache 2.0,
  Copyright 2026 Anthropic, PBC). The proof of the last there splits into the ramified, split and
  inert cases; here the residue Frobenius on `ζ` treats all primes at once.
* `conjPlace_ne_of_even_orderOf_placeOfInt` is adapted from `New.Data.IsExceptional.star_ne` in
  `grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean` of the same repository at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open NumberField IsCMField IsDedekindDomain

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters) {s : ℕ}

variable {w : HeightOneSpectrum (𝓞 (P.hostField s))}

/-- **`β_K * conj β_K ∉ w`.** A finite place `w` of the host field with `w.conjPlace = w` does
not contain `(d + 1) / 4`, the norm `β_K * conj β_K` of `β_K = (1 + √−d) / 2`:
it would contain `β_K` and `conj β_K = 1 − β_K`. -/
theorem natCast_d_add_one_div_four_notMem_of_conjPlace_eq (hw : w.conjPlace = w) :
    (((P.d + 1) / 4 : ℕ) : 𝓞 (P.hostField s)) ∉ w.asIdeal := by
  rw [← P.hostTraceOne_mul_complexConj s]
  intro h
  have hiff := w.ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq hw (P.hostTraceOne s)
  have hβ : P.hostTraceOne s ∈ w.asIdeal := (w.isPrime.mem_or_mem h).elim id hiff.1
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (P.hostTraceOne_add_complexConj s ▸ add_mem hβ (hiff.2 hβ)))

/-- **`p ∤ q₁`.** The prime `p` below a finite place `w` of the host field with `w.conjPlace = w`
does not divide `q₁`, since `q₁` divides a power of `(d + 1) / 4 = β_K * conj β_K ∉ w`. The
statement holds for every natural number `p` with `p ∈ w`. -/
theorem not_dvd_q₁_of_conjPlace_eq {p : ℕ}
    (hp : (p : 𝓞 (P.hostField s)) ∈ w.asIdeal) (hw : w.conjPlace = w) : ¬ p ∣ P.q₁ s := by
  rintro ⟨c, hc⟩
  obtain ⟨a, ha⟩ := P.q₁_dvd_norm_pow s
  refine P.natCast_d_add_one_div_four_notMem_of_conjPlace_eq hw
    (w.isPrime.mem_of_pow_mem (P.q₁ s) ?_)
  rw [← Nat.cast_pow, ha, hc, mul_assoc, Nat.cast_mul]
  exact w.asIdeal.mul_mem_right _ hp

/-- **`q₁ ∣ p ^ n + 1`.** If `p` is the prime below a finite place `w` of the host field with
`w.conjPlace = w`, then some power of `p` is `−1` modulo `q₁`. Conjugation acts on `𝓞 E ⧸ w` as
`x ↦ x ^ p ^ n`, and evaluating at `ζ` gives the divisibility. -/
theorem exists_q₁_dvd_pow_add_one_of_conjPlace_eq {p : ℕ} [hp : Fact p.Prime]
    (hpw : (p : 𝓞 (P.hostField s)) ∈ w.asIdeal) (hw : w.conjPlace = w) :
    ∃ n : ℕ, P.q₁ s ∣ p ^ n + 1 := by
  let k := 𝓞 (P.hostField s) ⧸ w.asIdeal
  let _ : Field k := Ideal.Quotient.field w.asIdeal
  have : Finite k := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 hpw)
  -- Conjugation descends to the residue field, where it is a power of the Frobenius.
  let f : k →+* k := Ideal.Quotient.lift w.asIdeal
    ((Ideal.Quotient.mk w.asIdeal).comp (ringOfIntegersComplexConj (P.hostField s) : _ →+* _))
    fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.2
      ((w.ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq hw x).2 hx)
  obtain ⟨n, hn⟩ := f.exists_eq_iterateFrobenius (p := p)
  have : NeZero (P.q₁ s) := ⟨(P.q₁_pos s).ne'⟩
  have hr := P.isPrimitiveRoot_hostRoot s
  let ζ := hr.toInteger
  have hζ : IsPrimitiveRoot ζ (P.q₁ s) := hr.toInteger_isPrimitiveRoot
  have hconj : ringOfIntegersComplexConj (P.hostField s) ζ * ζ = 1 := by
    apply RingOfIntegers.ext
    push_cast [coe_ringOfIntegersComplexConj, ζ, hr.coe_toInteger]
    rw [complexConj_eq_inv_of_pow_eq_one (P.q₁_pos s).ne' hr.pow_eq_one]
    exact inv_mul_cancel₀ (hr.ne_zero (P.q₁_pos s).ne')
  -- The image of `ζ` in `k` is a primitive `q₁`-th root of unity, since `p ∤ q₁`.
  have : NeZero ((P.q₁ s : ℕ) : k) :=
    ⟨(CharP.cast_eq_zero_iff k p _).not.2 (P.not_dvd_q₁_of_conjPlace_eq hpw hw)⟩
  have hζk : IsPrimitiveRoot (Ideal.Quotient.mk w.asIdeal ζ) (P.q₁ s) :=
    Polynomial.isPrimitiveRoot_map_of_isRoot_cyclotomic (hζ.isRoot_cyclotomic (P.q₁_pos s)) _
  have hpow : Ideal.Quotient.mk w.asIdeal ζ ^ (p ^ n + 1) = 1 := by
    rw [pow_succ, ← iterateFrobenius_def, ← hn, ← map_one (Ideal.Quotient.mk w.asIdeal), ← hconj,
      map_mul]
    simp only [f, Ideal.Quotient.lift_mk, RingHom.comp_apply, RingHom.coe_coe]
  exact ⟨n, hζk.dvd_of_pow_eq_one _ hpow⟩

/-- If the label `u(-p)` of a prime `p` has even order, no finite place of the host above `p`
equals its complex conjugate. -/
theorem conjPlace_ne_of_even_orderOf_placeOfInt {p : ℕ} [Fact p.Prime]
    (hpw : (p : 𝓞 (P.hostField s)) ∈ w.asIdeal)
    (heven : Even (orderOf (P.placeOfInt s (-(p : ℤ))))) : w.conjPlace ≠ w := by
  intro hw
  obtain ⟨n, hn⟩ := P.exists_q₁_dvd_pow_add_one_of_conjPlace_eq hpw hw
  -- `n` is odd, since `-1` is not a square modulo `4 ∣ q₁`.
  have hodd : Odd n := by
    by_contra h
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp h
    have h4 := (ZMod.natCast_eq_zero_iff _ _).2 ((P.four_dvd_q₀.trans (P.q₀_dvd_q₁ s)).trans hn)
    push_cast [pow_add] at h4
    exact (by decide : ∀ a : ZMod 4, a * a + 1 ≠ 0) _ h4
  -- Hence `u(-p) ^ n = u(-p ^ n) = 1`, so the order of `u(-p)` is odd.
  have hone : P.placeOfInt s (-(p : ℤ)) ^ n = 1 := by
    have h1 : ((-((p : ℤ) ^ n) : ℤ) : ZMod (P.q₁ s)) = 1 := by
      have := (ZMod.natCast_eq_zero_iff _ _).2 hn
      push_cast at this ⊢
      rw [neg_eq_iff_add_eq_zero, this]
    rw [← P.placeOfInt_neg_pow s _ hodd, placeOfInt_def, h1, Units.unitOrOne_one]
  exact Nat.not_even_iff_odd.mpr (hodd.of_dvd_nat (orderOf_dvd_of_pow_eq_one hone)) heven

/-- **`p ≡ −1 (mod 2 ^ (s + 1))`.** The prime `p` below a finite place `w` of the host field with
`w.conjPlace = w` is `−1` modulo `2 ^ (s + 1)`, since `q₁ ∣ p ^ n + 1` for some `n`. -/
theorem natCast_eq_neg_one_of_conjPlace_eq {p : ℕ} [Fact p.Prime]
    (hpw : (p : 𝓞 (P.hostField s)) ∈ w.asIdeal) (hw : w.conjPlace = w) :
    (p : ZMod (2 ^ (s + 1))) = -1 := by
  obtain ⟨n, hq⟩ := P.exists_q₁_dvd_pow_add_one_of_conjPlace_eq hpw hw
  -- `n ≠ 0`, since `4 ∣ q₁ ∣ p ^ n + 1`.
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := Nat.le_of_dvd two_pos ((P.four_dvd_q₀.trans (P.q₀_dvd_q₁ s)).trans hq)
    omega
  refine ZMod.eq_neg_one_of_pow_eq_neg_one hn0 (eq_neg_of_add_eq_zero_left ?_)
  exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 ((P.two_pow_succ_dvd_q₁ s).trans hq)

end TauCeti.OneSidedBound.Parameters
