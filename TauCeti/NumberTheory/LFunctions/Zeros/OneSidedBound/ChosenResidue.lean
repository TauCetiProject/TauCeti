/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
public import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SplitPrimes
import TauCeti.NumberTheory.NumberField.Ideal.ResidueCharacter
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic

/-!
# Residue characters at the principal level of the cyclotomic host

When the principal level primes satisfy the cyclotomic congruence, the places dividing
an integral factor of the level have prime residue cardinality. The same congruence
allows a common character order at these places and ensures that the powered characters
kill the reductions of the cyclotomic roots of unity.

The level and the orders are those of `New.Data.q_eq_levelPrime` and `New.Data.chiMLocal`
in `New/Derivatives/Field/ChosenPlaces.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

open IsDedekindDomain NumberField
open scoped IntermediateField NumberField

namespace TauCeti.OneSidedBound.Parameters

/-- If the rational prime below `w` is `1` modulo `q₂(s)`, the residue cardinality of `w`
is that rational prime. -/
theorem absNorm_eq_rationalPrimeBelow_of_level_modEq_one (P : Parameters) {s : ℕ}
    (w : HeightOneSpectrum (𝓞 (P.hostField s)))
    (hw : rationalPrimeBelow w ≡ 1 [MOD P.q₂ s]) :
    w.asIdeal.absNorm = rationalPrimeBelow w := by
  have : Fact (rationalPrimeBelow w).Prime := ⟨prime_rationalPrimeBelow w⟩
  have : w.asIdeal.LiesOver (Ideal.span {(rationalPrimeBelow w : ℤ)}) :=
    ⟨(under_eq_span_rationalPrimeBelow w).symm⟩
  let n := P.q₁ s * P.d
  have hn : n ≠ 0 := Nat.mul_ne_zero (NeZero.ne _) P.prime_d.ne_zero
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  let : IsCyclotomicExtension {n} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  exact w.asIdeal.absNorm_eq_of_ncard_primesOver_eq_finrank <|
    P.ncard_primesOver_eq_finrank_of_level_modEq_one s
      (IntermediateField.inclusion (P.hostField_le_cyclotomic s hζ)) hw

/-- An integral divisor `z` of the principal level `M` selects finitely many places of the
cyclotomic host. When every prime factor of `M` is `1` modulo `q₂(s)^2`, these places have
prime residue cardinality and admit characters of order `q₂(s)^2`. Their `q₂(s)`th powers
have order `q₂(s)` on the selected places and kill `q₁(s)`-torsion everywhere. The original
characters are principal off the selected places. -/
theorem exists_chosen_residueCharacterFamily (P : Parameters) (s : ℕ) {M : ℕ}
    {z : 𝓞 (P.hostField s)} (hz : z ∣ (M : 𝓞 (P.hostField s)))
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ M → p ≡ 1 [MOD P.q₂ s ^ 2]) :
    ∃ χ : (w : HeightOneSpectrum (𝓞 (P.hostField s))) →
        MulChar (𝓞 (P.hostField s) ⧸ w.asIdeal) ℂ,
      {w : HeightOneSpectrum (𝓞 (P.hostField s)) | z ∈ w.asIdeal}.Finite ∧
      (∀ w, z ∈ w.asIdeal → w.asIdeal.absNorm = rationalPrimeBelow w ∧
        orderOf (χ w) = P.q₂ s ^ 2 ∧ orderOf (χ w ^ P.q₂ s) = P.q₂ s) ∧
      (∀ w, z ∉ w.asIdeal → χ w = 1) ∧
      ∀ w (u : (𝓞 (P.hostField s) ⧸ w.asIdeal)ˣ), u ^ P.q₁ s = 1 → (χ w ^ P.q₂ s) u = 1 := by
  have hq : P.q₁ s ∣ P.q₂ s := (dvd_mul_right _ _).trans (P.q₁_mul_d_dvd_q₂ s)
  have hq₂ : P.q₂ s ≠ 0 := by
    rw [P.q₂_def]
    exact pow_ne_zero _ (Nat.mul_ne_zero P.q₀_pos.ne' P.prime_d.ne_zero)
  have h₂ : 2 ∣ P.q₂ s ^ 2 :=
    ((P.two_dvd_q₀.trans (P.q₀_dvd_q₁ s)).trans hq).trans (dvd_pow_self _ (by decide))
  have hM : M ≠ 0 := by
    intro heq
    have h := h₂.trans (hlevel 2 Nat.prime_two (heq ▸ dvd_zero 2)).symm.dvd'
    norm_num at h
  have hmem := Ideal.mem_span_singleton.mpr hz
  obtain ⟨χ, hord, hout, _⟩ := (Ideal.span {z}).exists_residueCharacterFamily hmem
    (r := 1) (m := P.q₂ s ^ 2) fun p hp hpM ↦ by
      simpa only [one_mul] using (hlevel p hp hpM).symm.dvd'
  refine ⟨χ, ?_, ?_, fun w hw ↦ hout w (mt w.asIdeal.span_singleton_le_iff_mem.mp hw), ?_⟩
  · have hz₀ : z ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.cast_ne_zero.mpr hM) hz
    exact (Ideal.finite_factors (by simpa : Ideal.span {z} ≠ ⊥)).subset fun w hw ↦
      Ideal.dvd_span_singleton.mpr hw
  · intro w hw
    have hdiv : rationalPrimeBelow w ∣ M :=
      (w.asIdeal_dvd_span_natCast_iff M).mp
        (Ideal.dvd_span_singleton.mpr (w.asIdeal.mem_of_dvd hz hw))
    have horder := hord w (w.asIdeal.span_singleton_le_iff_mem.mpr hw)
    have hmod := (hlevel _ (prime_rationalPrimeBelow w) hdiv).of_dvd
      (dvd_pow_self (P.q₂ s) (by decide : 2 ≠ 0))
    refine ⟨P.absNorm_eq_rationalPrimeBelow_of_level_modEq_one w hmod, horder, ?_⟩
    rw [orderOf_pow_of_dvd hq₂ (horder ▸ dvd_pow_self _ (by decide)), horder, sq,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq₂)]
  · intro w u hu
    have hu' := orderOf_dvd_iff_pow_eq_one.mpr hu
    have hpow : u ^ P.q₂ s = 1 := orderOf_dvd_iff_pow_eq_one.mp (hu'.trans hq)
    rw [MulChar.pow_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, map_one]

end TauCeti.OneSidedBound.Parameters
