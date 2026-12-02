/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.DedekindDomain.Different
import TauCeti.NumberTheory.NumberField.CMField.GaussianNorm
import TauCeti.NumberTheory.NumberField.CMField.ResidueField
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Integral norms that are uniformizers in prescribed congruence classes

In a CM number field `E` containing primitive fourth and seventh roots of unity, we construct for
any nonzero `R, n : ℕ` a natural number `D ≡ -1 (mod R)` that is an integral relative norm
`α * conj α` from `𝓞 E`, together with a finite place `P` prime to `n` at which `-D` is a
uniformizer.

This supplies the arithmetic input for a quadratic step `E(√(α t))` with `t` totally real: the
uniformizer condition forces ramification of `E(√(-D))` at `P` (away from `n`), while the relative
norm and congruence conditions control the local splitting at the remaining places.

## Main results

* `IsPrimitiveRoot.exists_mul_ringOfIntegersComplexConj_eq`: every integer `1 + b * (2 + 8 * b)`
  for `b : ℤ` is an integral relative norm `z * conj z` when `E` contains a primitive seventh root
  of unity.
* `IsPrimitiveRoot.exists_norm_uniformizer`: existence of `D`, `α`, and `P` with `R ∣ D + 1`,
  `α * conj α = D`, `(n : 𝓞 E) ∉ P.asIdeal`, and `P.valuation E (-D) = exp (-1)`.

## Provenance

Adapted from `New.GaloisRep.exists_norm_uniformiser` in `src/Lib/GaloisRep/Main/QuadraticStep.lean`
of [grh-lean](https://github.com/lsernau/grh-lean) (commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalised to primitive fourth and seventh roots of unity without requiring `4 ∣ R`.
-/

public section

open Ideal IsDedekindDomain NumberField NumberField.IsCMField

namespace IsPrimitiveRoot

/-- In a CM field containing a primitive seventh root of unity, every integer of the form
`1 + b * (2 + 8 * b)` for `b : ℤ` is an integral relative norm `z * conj z`. -/
theorem exists_mul_ringOfIntegersComplexConj_eq {E : Type*} [Field E]
    [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] {ζ₇ : E} (h₇ : IsPrimitiveRoot ζ₇ 7)
    (b : ℤ) :
    ∃ z : 𝓞 E, z * ringOfIntegersComplexConj E z = ((1 + b * (2 + 8 * b) : ℤ) : 𝓞 E) := by
  let η : 𝓞 E := ⟨ζ₇, h₇.isIntegral (by decide)⟩
  have hη_val : algebraMap (𝓞 E) E η = ζ₇ := RingOfIntegers.map_mk _ _
  have hη : IsPrimitiveRoot η 7 :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 E) E)
      (hη_val.symm ▸ h₇) Subtype.val_injective
  obtain ⟨hadd, hmul⟩ := add_eq_one_and_mul_eq_two_of_isPrimitiveRoot_seven hη
  refine ⟨1 + 2 * (b : 𝓞 E) * -(η + η ^ 2 + η ^ 4), ?_⟩
  rw [map_add, map_one, map_mul, map_mul, map_ofNat, map_intCast]
  push_cast
  linear_combination 2 * (b : 𝓞 E) * hadd + 4 * (b : 𝓞 E) ^ 2 * hmul

/-- Given nonzero `R, n : ℕ` in a CM number field `E` containing primitive fourth and seventh roots
of unity, there exist `D : ℕ`, `α : 𝓞 E`, and a finite place `P` of `E` with `R ∣ D + 1`,
`α * conj α = D`, `(n : 𝓞 E) ∉ P.asIdeal`, and `P.valuation E (-D) = WithZero.exp (-1)`. -/
theorem exists_norm_uniformizer {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    {R n : ℕ} (hR : R ≠ 0) (hn : n ≠ 0) :
    ∃ (D : ℕ) (α : 𝓞 E) (P : HeightOneSpectrum (𝓞 E)),
      R ∣ D + 1 ∧ α * ringOfIntegersComplexConj E α = D ∧ (n : 𝓞 E) ∉ P.asIdeal ∧
      P.valuation E (-(D : E)) = WithZero.exp (-1) := by
  let R' : ℕ := Nat.lcm 4 R
  have hR' : R' ≠ 0 := Nat.lcm_ne_zero (by decide) hR
  obtain ⟨j, b, hb_odd, hRb⟩ := Nat.exists_eq_two_pow_mul_odd hR'
  let C : ℕ := 1 + b * (2 + 8 * b)
  have hC_mod4 : C % 4 = 3 := by obtain ⟨t, rfl⟩ := hb_odd; dsimp [C]; ring_nf; omega
  have hC_cop : C.Coprime R' := hRb ▸
    ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right j).mul_right (by simp [C])
  have : NeZero R' := ⟨hR'⟩
  obtain ⟨q, hq_gt, hq, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (-ZMod.unitOfCoprime C hC_cop)⁻¹.isUnit
      (C * n * Ideal.absNorm (differentIdeal ℤ (𝓞 E)))
  have hD' : R' ∣ C * q + 1 :=
    (ZMod.natCast_eq_zero_iff ..).mp (by simp [hq_mod, neg_add_eq_zero])
  have hq_mod4 : q % 4 ≠ 3 := by
    have h4D : (C * q + 1) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp ((Nat.dvd_lcm_left 4 R).trans hD')
    rw [Nat.add_mod, Nat.mul_mod, hC_mod4] at h4D; omega
  obtain ⟨β, hβ⟩ := h₇.exists_mul_ringOfIntegersComplexConj_eq (b : ℤ)
  obtain ⟨γ, hγ⟩ := hq.exists_mul_ringOfIntegersComplexConj_eq hq_mod4 h₄
  obtain ⟨M, hM_prime, hM_ne, hMq⟩ := NumberField.exists_prime_ne_zero_liesOver (K := E) q hq
  let P : HeightOneSpectrum (𝓞 E) := ⟨M, hM_prime, hM_ne⟩
  have : P.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) := hMq
  have hdiff_pos : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 E)) :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp differentIdeal_ne_bot)
  have h_ndvd : ¬ q ∣ C * n * Ideal.absNorm (differentIdeal ℤ (𝓞 E)) := fun h ↦
    not_le_of_gt hq_gt (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by dsimp [C]; omega)
      (Nat.pos_of_ne_zero hn)) hdiff_pos) h)
  obtain ⟨⟨hq_C, hq_n⟩, hq_diff⟩ :
      (¬ q ∣ C ∧ ¬ q ∣ n) ∧ ¬ q ∣ Ideal.absNorm (differentIdeal ℤ (𝓞 E)) := by
    simpa [hq.dvd_mul, not_or] using h_ndvd
  have hP_ndvd : ¬ P.asIdeal ∣ differentIdeal ℤ (𝓞 E) := fun h ↦
    hq_diff ((Ideal.natCast_mem_iff_dvd_of_liesOver P.asIdeal).mp
      (Ideal.dvd_iff_le.mp h (differentIdeal ℤ (𝓞 E)).absNorm_mem))
  have : Algebra.IsUnramifiedAt ℤ P.asIdeal := not_dvd_differentIdeal_iff.mp hP_ndvd
  refine ⟨C * q, β * γ, P, (Nat.dvd_lcm_right 4 R).trans hD', ?_,
    (Ideal.natCast_mem_iff_dvd_of_liesOver P.asIdeal).not.mpr hq_n, ?_⟩
  · rw [map_mul, mul_mul_mul_comm, hβ, hγ]
    push_cast [C]
    ring
  · rw [Valuation.map_neg, Nat.cast_mul, map_mul,
      ← map_natCast (algebraMap (𝓞 E) E) C, ← map_natCast (algebraMap (𝓞 E) E) q,
      P.valuation_of_algebraMap, P.valuation_of_algebraMap,
      P.intValuation_eq_one_iff.mpr
        ((Ideal.natCast_mem_iff_dvd_of_liesOver P.asIdeal).not.mpr hq_C),
      one_mul, P.intValuation_natCast_eq_exp_neg_ramificationIdx,
      Ideal.ramificationIdx_eq_one_of_isUnramifiedAt, Nat.cast_one]

end IsPrimitiveRoot
