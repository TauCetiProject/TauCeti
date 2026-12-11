/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Field
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import TauCeti.Data.ZMod.DyadicOrder
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable

/-!
# Finite places of the host field fixed by complex conjugation

Let `E = K(ζ)` be the host field of level `s`, with `K = ℚ(√−d)` and `ζ` a primitive root of
unity of order `q₁ = q₁(s)`, and let `w` be a finite place of `E` above the prime `p` with
`w̄ = w`. Then `w` does not contain the norm `β_K β̄_K = (d + 1) / 4` of the trace-one integer
`β_K = (1 + √−d) / 2`, so `p ∤ q₁`, and `p ≡ −1 (mod 2 ^ (s + 1))`.

The first statement holds because `w` would contain both `β_K` and `β̄_K = 1 − β_K`. For the last,
conjugation fixes `w`, so it acts on the finite residue field `𝓞 E ⧸ w` as a power `x ↦ x ^ p ^ n`
of the Frobenius (`TauCeti.FiniteField.exists_eq_iterateFrobenius`); on `ζ` this gives
`ζ ^ (p ^ n + 1) ≡ 1 (mod w)`, hence `q₁ ∣ p ^ n + 1` because `p ∤ q₁`. As `4 ∣ q₁`, the exponent
`n` is positive, and modulo `2 ^ (s + 1)` the only root of `−1` of positive degree is `−1`
(`ZMod.eq_neg_one_of_pow_eq_neg_one`). This argument needs no case distinction between ramified,
split and inert `p`.

## Main results

* `TauCeti.OneSidedBound.Parameters.natCast_d_add_one_div_four_notMem_of_conjPlace_eq`: the
  integer `(d + 1) / 4 = β_K β̄_K` is not in a conjugation-fixed place.
* `TauCeti.OneSidedBound.Parameters.not_dvd_q₁_of_conjPlace_eq`: no natural number in such a
  place, in particular not the prime below it, divides `q₁`.
* `TauCeti.OneSidedBound.Parameters.natCast_eq_neg_one_of_conjPlace_eq`: that prime is `−1`
  modulo `2 ^ (s + 1)`.

## Provenance

* Adapted from `New.Parameters.betaKInE_mul_star_notMem_of_star_eq`,
  `New.Parameters.not_dvd_q₁_of_star_eq` and `New.Parameters.natCast_eq_neg_one_of_star_eq` in
  `New/Derivatives/Field/PrimeDecomposition.lean` of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit `72fead1` (Apache 2.0,
  Copyright 2026 Anthropic, PBC). The last proof there splits into the ramified, split and inert
  cases; here the residue Frobenius on `ζ` treats all primes at once.
-/

public section

open NumberField IsCMField IsDedekindDomain

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters) {s : ℕ}

/-- The trace-one integer `β_K = (1 + √−d) / 2` of the host field: its trace is `1` and its norm
is `(d + 1) / 4`. -/
private theorem exists_add_conj_eq_one_and_mul_conj_eq :
    ∃ β : 𝓞 (P.hostField s), β + ringOfIntegersComplexConj _ β = 1 ∧
      β * ringOfIntegersComplexConj _ β = (((P.d + 1) / 4 : ℕ) : 𝓞 (P.hostField s)) := by
  set r := algebraMap P.baseField (P.hostField s) P.baseRoot
  have hr : r ^ 2 = algebraMap ℤ (P.hostField s) (-(P.d : ℤ)) := by
    rw [← map_pow, P.baseRoot_sq_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
  have hd : -(P.d : ℤ) % 4 = 1 := by have := P.d_mod_eight; omega
  have hc : complexConj (P.hostField s) r = -r := by
    apply Subtype.ext
    simp [r]
  have hc' : complexConj (P.hostField s) ((1 + r) / 2) = 1 - (1 + r) / 2 := by
    rw [map_div₀, map_add, map_one, hc, map_ofNat]
    ring
  refine ⟨⟨(1 + r) / 2, TauCeti.isIntegral_one_add_div_two_of_sq_eq hr hd⟩, ?_, ?_⟩ <;>
    apply RingOfIntegers.ext
  -- `change` unfolds the coercion `𝓞 E → E` of these sums and products: it is the ring hom
  -- `algebraMap`, and `coe_mk`, `coe_ringOfIntegersComplexConj` hold by `rfl`.
  · change (1 + r) / 2 + complexConj (P.hostField s) ((1 + r) / 2) = 1
    rw [hc']
    ring
  · change (1 + r) / 2 * complexConj (P.hostField s) ((1 + r) / 2) = (((P.d + 1) / 4 : ℕ) : _)
    have h4 : (4 : P.hostField s) * (((P.d + 1) / 4 : ℕ) : P.hostField s) = P.d + 1 := by
      exact_mod_cast Nat.mul_div_cancel' P.four_dvd_d_add_one
    have hr' : r ^ 2 = -(P.d : P.hostField s) := by simpa using hr
    rw [hc']
    linear_combination (-(1 : P.hostField s) / 4) * hr' - h4 / 4

variable {w : HeightOneSpectrum (𝓞 (P.hostField s))}

/-- **`β_K β̄_K ∉ w`.** A finite place `w` of the host field with `w̄ = w` does not contain
`(d + 1) / 4`, the norm `β_K β̄_K` of `β_K = (1 + √−d) / 2`: it would contain `β_K` and
`β̄_K = 1 − β_K`. -/
theorem natCast_d_add_one_div_four_notMem_of_conjPlace_eq (hw : w.conjPlace = w) :
    (((P.d + 1) / 4 : ℕ) : 𝓞 (P.hostField s)) ∉ w.asIdeal := by
  obtain ⟨β, hsum, hprod⟩ := P.exists_add_conj_eq_one_and_mul_conj_eq (s := s)
  rw [← hprod]
  intro h
  have hiff := w.ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq hw β
  have hβ : β ∈ w.asIdeal := (w.isPrime.mem_or_mem h).elim id hiff.1
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (hsum ▸ add_mem hβ (hiff.2 hβ)))

/-- **`p ∤ q₁`.** The prime `p` below a finite place `w` of the host field with `w̄ = w` does not
divide `q₁`, since `q₁` divides a power of `(d + 1) / 4 = β_K β̄_K ∉ w`. The statement holds
for every natural number `p` with `p ∈ w`. -/
theorem not_dvd_q₁_of_conjPlace_eq {p : ℕ}
    (hp : (p : 𝓞 (P.hostField s)) ∈ w.asIdeal) (hw : w.conjPlace = w) : ¬ p ∣ P.q₁ s := by
  rintro ⟨c, hc⟩
  obtain ⟨a, ha⟩ := P.q₁_dvd_norm_pow s
  refine P.natCast_d_add_one_div_four_notMem_of_conjPlace_eq hw
    (w.isPrime.mem_of_pow_mem (P.q₁ s) ?_)
  rw [← Nat.cast_pow, ha, hc, mul_assoc, Nat.cast_mul]
  exact w.asIdeal.mul_mem_right _ hp

/-- **`p ≡ −1 (mod 2 ^ (s + 1))`.** The prime `p` below a finite place `w` of the host field with
`w̄ = w` is `−1` modulo `2 ^ (s + 1)`. Conjugation acts on `𝓞 E ⧸ w` as `x ↦ x ^ p ^ n`, so
`q₁ ∣ p ^ n + 1` by evaluating at `ζ`. -/
theorem natCast_eq_neg_one_of_conjPlace_eq {p : ℕ} [hp : Fact p.Prime]
    (hpw : (p : 𝓞 (P.hostField s)) ∈ w.asIdeal) (hw : w.conjPlace = w) :
    (p : ZMod (2 ^ (s + 1))) = -1 := by
  let E := P.hostField s
  let k := 𝓞 E ⧸ w.asIdeal
  let _ : Field k := Ideal.Quotient.field w.asIdeal
  have : Finite k := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 hpw)
  -- Conjugation descends to the residue field, where it is a power of the Frobenius.
  let f : k →+* k := Ideal.Quotient.lift w.asIdeal
    ((Ideal.Quotient.mk w.asIdeal).comp (ringOfIntegersComplexConj E : 𝓞 E →+* 𝓞 E))
    fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.2
      ((w.ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq hw x).2 hx)
  obtain ⟨n, hn⟩ := TauCeti.FiniteField.exists_eq_iterateFrobenius (p := p) f
  let ζ : 𝓞 E := ⟨_, (P.isPrimitiveRoot_hostRoot s).isIntegral (P.q₁_pos s)⟩
  have hζ : IsPrimitiveRoot ζ (P.q₁ s) := (P.isPrimitiveRoot_hostRoot s).of_map_of_injective
    (f := algebraMap (𝓞 E) E) RingOfIntegers.coe_injective
  have hconj : ringOfIntegersComplexConj E ζ * ζ = 1 := by
    apply RingOfIntegers.ext
    -- As above, the coercion of `ringOfIntegersComplexConj E ζ * ζ` to `E` unfolds by `rfl`.
    change complexConj E (P.hostRoot s) * P.hostRoot s = 1
    rw [complexConj_eq_inv_of_pow_eq_one (P.q₁_pos s).ne' (P.isPrimitiveRoot_hostRoot s).pow_eq_one]
    exact inv_mul_cancel₀ ((P.isPrimitiveRoot_hostRoot s).ne_zero (P.q₁_pos s).ne')
  -- The image of `ζ` in `k` is a primitive `q₁`-th root of unity, since `p ∤ q₁`.
  have : NeZero ((P.q₁ s : ℕ) : k) :=
    ⟨(CharP.cast_eq_zero_iff k p _).not.2 (P.not_dvd_q₁_of_conjPlace_eq hpw hw)⟩
  have hζk : IsPrimitiveRoot (Ideal.Quotient.mk w.asIdeal ζ) (P.q₁ s) :=
    Polynomial.isPrimitiveRoot_map_of_isRoot_cyclotomic (hζ.isRoot_cyclotomic (P.q₁_pos s)) _
  have hpow : Ideal.Quotient.mk w.asIdeal ζ ^ (p ^ n + 1) = 1 := by
    rw [pow_succ, ← iterateFrobenius_def, ← hn, ← map_one (Ideal.Quotient.mk w.asIdeal), ← hconj,
      map_mul]
    simp only [f, Ideal.Quotient.lift_mk, RingHom.comp_apply, RingHom.coe_coe]
  have hq := hζk.dvd_of_pow_eq_one _ hpow
  -- `n ≠ 0`, since `4 ∣ q₁ ∣ p ^ n + 1`.
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := Nat.le_of_dvd two_pos ((P.four_dvd_q₀.trans (P.q₀_dvd_q₁ s)).trans hq)
    omega
  refine ZMod.eq_neg_one_of_pow_eq_neg_one hn0 (eq_neg_of_add_eq_zero_left ?_)
  exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 ((P.two_pow_succ_dvd_q₁ s).trans hq)

end TauCeti.OneSidedBound.Parameters
