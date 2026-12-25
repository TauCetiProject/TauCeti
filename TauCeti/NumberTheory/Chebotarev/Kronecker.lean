/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.SplittingField
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Kronecker's criterion for rationality

An algebraic integer is a rational integer if its reduction belongs to the prime field at
almost every prime. In a Galois closure, every automorphism occurs as arithmetic Frobenius
at infinitely many primes. The congruence therefore forces the difference between the
integer and each of its conjugates to vanish at infinitely many primes.

For general elements of a number field the corresponding conclusion is rationality.
The fraction representing the element may vary with the prime. This lets one apply the
criterion to residues in a partial fraction expansion using any locally valid denominators.

## References

* L. Kronecker, *Über die Irreducibilität von Gleichungen* (1880).
* A. Bostan, X. Caruso and J. Roques, *Algebraic solutions of linear differential equations:
  an arithmetic approach* (2024), Theorem 3.7 and the proof of Theorem 3.6.
-/

public section

open Filter IsDedekindDomain
open scoped NumberField

namespace NumberField

/-- Each element of a finite Galois group occurs as arithmetic Frobenius at infinitely
many primes of the extension field. -/
theorem Chebotarev.infinite_setOf_isArithFrobAt {K L : Type*} [Field K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (σ : Gal(L/K)) :
    {Q : HeightOneSpectrum (𝓞 L) | IsArithFrobAt (𝓞 K) σ Q.asIdeal}.Infinite := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := NumberField.of_tower ℚ L K
  apply Set.Infinite.of_image (f := HeightOneSpectrum.under (𝓞 K))
  refine (Chebotarev.infinite_frobeniusPrimeSet K L (ConjClasses.mk σ)).mono ?_
  intro v hv
  obtain ⟨⟨Q, hQ, hQv⟩, hσ⟩ :=
    Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
  exact ⟨⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, hσ,
    HeightOneSpectrum.under_eq_iff_liesOver.mpr hQv⟩

namespace RingOfIntegers

variable {L : Type*} [Field L] [NumberField L]

/-- **Kronecker's theorem** for algebraic integers. If the reduction of `c` is fixed by
the absolute Frobenius at all but finitely many primes, then `c` is an integer. -/
theorem exists_intCast_eq_of_forall_pow_sub_mem (c : 𝓞 L)
    (h : ∀ᶠ P : HeightOneSpectrum (𝓞 L) in cofinite,
      c ^ ringChar (𝓞 L ⧸ P.asIdeal) - c ∈ P.asIdeal) :
    ∃ n : ℤ, c = n := by
  obtain ⟨M, _, _, _, i, -⟩ := exists_isGalois_algHom_isPrimitiveRoot L 1
  let _ : Algebra L M := i.toRingHom.toAlgebra
  let x := algebraMap (𝓞 L) (𝓞 M) c
  have hfix (σ : Gal(M/ℚ)) : σ • x = x := by
    by_contra hne
    have havoid :=
      (TauCeti.finite_setOf_mem_asIdeal (sub_ne_zero.mpr hne)).eventually_cofinite_notMem
    have hgood := (HeightOneSpectrum.tendsto_under_cofinite (𝓞 L) (𝓞 M)).eventually h
    have hfreq := (Chebotarev.infinite_setOf_isArithFrobAt σ).frequently_cofinite
    obtain ⟨Q, hσ, hQ, hc⟩ := (hfreq.and_eventually (havoid.and hgood)).exists
    -- Both exponents are the norm of the contraction of Q to ℤ.
    have hf := (Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ Q.asIdeal).mp hσ x
    rw [MulSemiringAction.toAlgHom_apply, ← Ideal.absNorm_eq_natCard] at hf
    simp only [HeightOneSpectrum.under_asIdeal, Ideal.ringChar_quot, Ideal.under_under,
      Ideal.mem_under, map_sub, map_pow] at hc
    exact hQ (sub_add_sub_cancel (σ • x) _ x ▸ Q.asIdeal.add_mem hf hc)
  obtain ⟨n, hn⟩ := Algebra.IsInvariant.isInvariant (A := ℤ) x hfix
  refine ⟨n, RingOfIntegers.algebraMap.injective L M ?_⟩
  rw [map_intCast]
  exact hn.symm

end RingOfIntegers

/-- An element of a number field is rational exactly when, outside finitely many primes,
it has a fraction representation with invertible denominator modulo the prime and
Frobenius-fixed residue. -/
theorem exists_ratCast_eq_iff_eventually_residueField_pow_eq {L : Type*} [Field L]
    [NumberField L] (x : L) :
    (∃ q : ℚ, x = q) ↔ ∀ᶠ P : HeightOneSpectrum (𝓞 L) in cofinite,
      ∃ a b : 𝓞 L, b ∉ P.asIdeal ∧ x * b = a ∧
        let f := algebraMap (𝓞 L) P.asIdeal.ResidueField
        (f a / f b) ^ ringChar P.asIdeal.ResidueField = f a / f b := by
  constructor
  · rintro ⟨q, rfl⟩
    have hd : (q.den : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    filter_upwards [(TauCeti.finite_setOf_mem_asIdeal hd).eventually_cofinite_notMem] with P hP
    refine ⟨q.num, q.den, hP, ?_, ?_⟩
    · simp [Rat.cast_def, q.den_ne_zero]
    · have : Fact (ringChar P.asIdeal.ResidueField).Prime := ⟨CharP.prime_ringChar _⟩
      simp [← frobenius_def]
  · intro h
    -- Clear one global denominator before comparing with the local fractions.
    have : Algebra.IsAlgebraic ℤ L := .trans ℤ ℚ L
    obtain ⟨m, c, hm, hc⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) x).exists_nsmul_eq (𝓞 L)
    rw [nsmul_eq_mul, ← RingOfIntegers.coe_eq_algebraMap] at hc
    suffices ∃ n : ℤ, c = n by
      obtain ⟨n, rfl⟩ := this
      refine ⟨n / (m : ℚ), ?_⟩
      simp [eq_div_iff (Nat.cast_ne_zero.mpr hm : (m : L) ≠ 0), mul_comm x, hc]
    apply RingOfIntegers.exists_intCast_eq_of_forall_pow_sub_mem
    filter_upwards [h] with P hP
    obtain ⟨a, b, hb, hab, hpow⟩ := hP
    have hmul : c * b = (m : 𝓞 L) * a := by
      apply RingOfIntegers.ext
      simp [← hc, mul_assoc, hab]
    let f := algebraMap (𝓞 L) P.asIdeal.ResidueField
    have hfb : f b ≠ 0 := mt Ideal.algebraMap_residueField_eq_zero.mp hb
    have hfc : f c = m * (f a / f b) := by
      rw [← mul_div_assoc, eq_div_iff hfb]
      simpa using congrArg f hmul
    let _ := Ideal.Quotient.field P.asIdeal
    have : Fact (ringChar P.asIdeal.ResidueField).Prime := ⟨CharP.prime_ringChar _⟩
    rw [Algebra.ringChar_eq _ P.asIdeal.ResidueField, ← Ideal.algebraMap_residueField_eq_zero]
    simp only [map_sub, map_pow, sub_eq_zero]
    rw [hfc, mul_pow, hpow]
    rw [← frobenius_def, map_natCast]

end NumberField
