/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.NumberTheory.NumberField.CMField.GaussianNorm
import TauCeti.NumberTheory.NumberField.CMField.ResidueField

/-!
# Integral norms that are uniformisers in prescribed congruence classes

In a CM number field `E` containing primitive fourth and seventh roots of unity, we construct for
any nonzero `R, n : ℕ` a natural number `D ≡ -1 (mod R)` that is an integral relative norm
`α * conj α` from `𝓞 E`, together with a finite place `P` prime to `n` at which `-D` is a
uniformiser.

## Main results

* `NumberField.HeightOneSpectrum.natCast_notMem_asIdeal_of_not_dvd`: a height-one prime above a
  rational prime `q` contains no natural number not divisible by `q`.
* `NumberField.HeightOneSpectrum.valuation_natCast_prime_eq_exp_neg_one`: a rational prime `q` not
  dividing `Ideal.absNorm (differentIdeal ℤ (𝓞 E))` is a uniformiser at every finite place over `q`.
* `NumberField.IsCMField.exists_mul_ringOfIntegersComplexConj_eq_of_isPrimitiveRoot_seven`: every
  `1 + b * (2 + 8 * b)` is an integral relative norm `z * conj z` when `E` contains a primitive
  seventh root of unity.
* `NumberField.IsCMField.exists_norm_uniformiser_of_isPrimitiveRoot`: existence of `D`, `α`, and `P`
  with `R ∣ D + 1`, `α * conj α = D`, `(n : 𝓞 E) ∉ P.asIdeal`, and `P.valuation E (-D) = exp (-1)`.

## Provenance

Adapted from `New.GaloisRep.exists_norm_uniformiser` in `src/Lib/GaloisRep/Main/QuadraticStep.lean`
of [grh-lean](https://github.com/lsernau/grh-lean) (commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalised to primitive fourth and seventh roots of unity without requiring `4 ∣ R`.
-/

public section

open Ideal IsDedekindDomain NumberField NumberField.IsCMField

namespace NumberField

/-- If a height-one prime `P` of `𝓞 E` contains a rational prime `q`, then no natural number `m`
not divisible by `q` lies in `P.asIdeal`. -/
theorem HeightOneSpectrum.natCast_notMem_asIdeal_of_not_dvd {E : Type*} [Field E] [NumberField E]
    {q m : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ m) {P : HeightOneSpectrum (𝓞 E)}
    (hqP : (q : 𝓞 E) ∈ P.asIdeal) : (m : 𝓞 E) ∉ P.asIdeal := by
  intro hmP
  have hbez : (q : 𝓞 E) * ((Nat.gcdA q m : ℤ) : 𝓞 E) +
      (m : 𝓞 E) * ((Nat.gcdB q m : ℤ) : 𝓞 E) = 1 := by
    have h := Nat.gcd_eq_gcd_ab q m
    rw [hq.coprime_iff_not_dvd.mpr hnd] at h
    exact_mod_cast h.symm
  have h_one : (1 : 𝓞 E) ∈ P.asIdeal :=
    hbez ▸ add_mem (Ideal.mul_mem_right _ _ hqP) (Ideal.mul_mem_right _ _ hmP)
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h_one)

/-- A rational prime `q` that does not divide `Ideal.absNorm (differentIdeal ℤ (𝓞 E))` is a
uniformiser at every height-one prime `P` of `𝓞 E` lying above `q`. -/
theorem HeightOneSpectrum.valuation_natCast_prime_eq_exp_neg_one {E : Type*} [Field E]
    [NumberField E] {q : ℕ} (hq : q.Prime)
    (hdiff : ¬ q ∣ Ideal.absNorm (differentIdeal ℤ (𝓞 E)))
    {P : HeightOneSpectrum (𝓞 E)} (hqP : (q : 𝓞 E) ∈ P.asIdeal) :
    P.valuation E q = WithZero.exp (-1) := by
  have hq_ne : (q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have h_unram : (q : 𝓞 E) ∉ P.asIdeal ^ 2 := fun hq2 ↦ by
    have : (Ideal.span {(q : ℤ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hq)).irreducible
    have h_dvd_map : P.asIdeal ^ 2 ∣ (Ideal.span {(q : ℤ)}).map (algebraMap ℤ (𝓞 E)) := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.dvd_iff_le,
        Ideal.span_singleton_le_iff_mem]
      exact hq2
    have h_dvd_diff : P.asIdeal ∣ differentIdeal ℤ (𝓞 E) := by
      simpa using pow_sub_one_dvd_differentIdeal ℤ P.asIdeal 2 (by simp [hq.ne_zero]) h_dvd_map
    exact HeightOneSpectrum.natCast_notMem_asIdeal_of_not_dvd hq hdiff hqP
      (Ideal.dvd_iff_le.mp h_dvd_diff (differentIdeal ℤ (𝓞 E)).absNorm_mem)
  have h_mult : multiplicity P.asIdeal (Ideal.span {(q : 𝓞 E)}) = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd
      (by rwa [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem])
      (by rwa [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem])
  have h_eq : (q : E) = algebraMap (𝓞 E) E q := by simp
  rw [h_eq, P.valuation_of_algebraMap, P.intValuation_eq_exp_neg_multiplicity hq_ne, h_mult]
  simp

namespace IsCMField

/-- In a CM field containing a primitive seventh root of unity, every integer of the form
`1 + b * (2 + 8 * b)` is an integral relative norm `z * conj z`. -/
theorem exists_mul_ringOfIntegersComplexConj_eq_of_isPrimitiveRoot_seven {E : Type*} [Field E]
    [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] {ζ₇ : E} (h₇ : IsPrimitiveRoot ζ₇ 7)
    (b : ℕ) :
    ∃ z : 𝓞 E, z * ringOfIntegersComplexConj E z = (1 + b * (2 + 8 * b) : ℕ) := by
  let η : 𝓞 E := ⟨ζ₇, h₇.isIntegral (by decide)⟩
  have hη : IsPrimitiveRoot η 7 :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 E) E)
      (by exact h₇) Subtype.val_injective
  obtain ⟨hadd, hmul⟩ := add_eq_one_and_mul_eq_two_of_isPrimitiveRoot_seven hη
  refine ⟨1 + 2 * (b : 𝓞 E) * -(η + η ^ 2 + η ^ 4), ?_⟩
  rw [map_add, map_one, map_mul, map_mul, map_ofNat, map_natCast]
  push_cast
  linear_combination 2 * (b : 𝓞 E) * hadd + 4 * (b : 𝓞 E) ^ 2 * hmul

/-- Given nonzero `R, n : ℕ` in a CM number field `E` containing primitive fourth and seventh roots
of unity, there exist `D : ℕ`, `α : 𝓞 E`, and a finite place `P` of `E` with `R ∣ D + 1`,
`α * conj α = D`, `(n : 𝓞 E) ∉ P.asIdeal`, and `P.valuation E (-D) = WithZero.exp (-1)`. -/
theorem exists_norm_uniformiser_of_isPrimitiveRoot {E : Type*} [Field E] [NumberField E]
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
  obtain ⟨β, hβ⟩ := exists_mul_ringOfIntegersComplexConj_eq_of_isPrimitiveRoot_seven h₇ b
  obtain ⟨γ, hγ⟩ := hq.exists_mul_ringOfIntegersComplexConj_eq hq_mod4 h₄
  have : (Ideal.span {(q : ℤ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hq)).irreducible
  obtain ⟨M, hM, hMq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 E) (Ideal.span {(q : ℤ)})
  have hqM : (q : 𝓞 E) ∈ M := by
    simpa [Ideal.mem_comap] using hMq.over.le (Ideal.subset_span (rfl : (q : ℤ) ∈ {(q : ℤ)}))
  let P : HeightOneSpectrum (𝓞 E) :=
    ⟨M, hM.isPrime, fun hbot ↦ hq.ne_zero (by simpa [hbot] using hqM)⟩
  have hdiff_pos : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 E)) :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp differentIdeal_ne_bot)
  have h_ndvd : ¬ q ∣ C * n * Ideal.absNorm (differentIdeal ℤ (𝓞 E)) := fun h ↦
    not_le_of_gt hq_gt (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by dsimp [C]; omega)
      (Nat.pos_of_ne_zero hn)) hdiff_pos) h)
  obtain ⟨⟨hq_C, hq_n⟩, hq_diff⟩ :
      (¬ q ∣ C ∧ ¬ q ∣ n) ∧ ¬ q ∣ Ideal.absNorm (differentIdeal ℤ (𝓞 E)) := by
    simpa [hq.dvd_mul, not_or] using h_ndvd
  refine ⟨C * q, β * γ, P, (Nat.dvd_lcm_right 4 R).trans hD', ?_,
    HeightOneSpectrum.natCast_notMem_asIdeal_of_not_dvd hq hq_n hqM, ?_⟩
  · rw [map_mul]
    calc β * γ * (ringOfIntegersComplexConj E β * ringOfIntegersComplexConj E γ)
        = (β * ringOfIntegersComplexConj E β) * (γ * ringOfIntegersComplexConj E γ) := by ring
      _ = ((C * q : ℕ) : 𝓞 E) := by rw [hβ, hγ]; push_cast [C]; rfl
  · rw [Valuation.map_neg, Nat.cast_mul, map_mul,
      HeightOneSpectrum.valuation_natCast_prime_eq_exp_neg_one hq hq_diff hqM,
      ← map_natCast (algebraMap (𝓞 E) E) C, P.valuation_of_algebraMap,
      P.intValuation_eq_one_iff.mpr
        (HeightOneSpectrum.natCast_notMem_asIdeal_of_not_dvd hq hq_C hqM), one_mul]

end IsCMField

end NumberField
