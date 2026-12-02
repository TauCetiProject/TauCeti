/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.FrobeniusRiesz.AdmissiblePair
public import TauCeti.NumberTheory.FrobeniusRiesz.DyadicConductor
import Mathlib.Data.Nat.GCD.Prime
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.FrobeniusRiesz.Host.Degree
import TauCeti.NumberTheory.FrobeniusRiesz.Host.Splitting
import TauCeti.NumberTheory.NumberField.Global.RayClass.Rat
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic

/-!
# Splitting at the conductor of a dyadic host

For hosts built from an admissible auxiliary pair at a sufficiently deep layer, the primes
dividing the conductor split in the relative CM extension, provided the other prime factors
of the base conductor lie within the admissibility cutoff. The real degree is a multiple of
four and the conductor is a multiple of `16 * q * d`. These conditions let one use the split
local factors at the conductor when constructing unramified Hecke characters with prescribed
infinity type.

The conditions are those used in Levent Alpöge's `UpperTheory.Top.IsChiField` in
[`ExistsPageN.lean`][source].

[source]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/CharacterBoxes/ExistsPageN.lean
-/

public section

open IntermediateField Module NumberField TauCeti.ClassFieldTheory
open scoped NumberField

namespace TauCeti.FrobeniusRiesz

/-- The real degree of the host is divisible by four, and each finite prime of the maximal real
subfield over a rational prime dividing the finite conductor splits completely in the host. -/
structure HostSplitting (E : Type) [Field E] [NumberField E] : Prop where
  /-- The real degree is divisible by four. -/
  four_dvd_finrank : 4 ∣ finrank ℚ (maximalRealSubfield E)
  /-- There is a full complement of primes above each prime over the conductor. -/
  ncard_primesOver_eq_finrank {p : ℕ} (hp : p.Prime)
    (hcond : p ∣ Ideal.absNorm (abelianConductor ℚ E).finitePart)
    {w : Ideal (𝓞 (maximalRealSubfield E))} (hw : w ∈ (Ideal.span {(p : ℤ)}).primesOver _) :
    (w.primesOver (𝓞 E)).ncard = finrank (maximalRealSubfield E) E

/-- The splitting condition implies that the relative extension of the host over its
maximal real subfield is unramified at every finite prime, including those away from the
conductor. -/
theorem HostSplitting.isUnramifiedAt {E : Type} [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] (h : HostSplitting E) (Q : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) :
    Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) Q.asIdeal := by
  let v := Q.under (𝓞 ℚ)
  let w := Q.under (𝓞 (maximalRealSubfield E))
  by_cases hv : v ∈ (abelianConductor ℚ E).support
  · have : w.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.tower_bot Q.asIdeal w.asIdeal v.asIdeal
    have hw := Rat.HeightOneSpectrum.liesOver_span_absNorm v w.asIdeal
    exact Ideal.isUnramifiedAt_of_ncard_primesOver_eq_finrank w.asIdeal
      (h.ncard_primesOver_eq_finrank (Rat.HeightOneSpectrum.prime_absNorm_asIdeal v)
        (GlobalNumberFields.mem_support_rat_iff.mp hv) ⟨inferInstance, hw⟩) Q.asIdeal
  · have : Algebra.IsUnramifiedAt (𝓞 ℚ) Q.asIdeal :=
      (isAdmissibleModulus_abelianConductor (K := ℚ) (L := E)).isUnramifiedAt_of_notMem_support hv Q
    exact Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 ℚ) Q.asIdeal

end TauCeti.FrobeniusRiesz

namespace TauCeti.IsAdmissibleAuxiliaryPair

open FrobeniusRiesz

/-- For an admissible pair, the real degree is a multiple of four and every prime above the
host conductor splits completely in the relative CM extension. The layer bound detects `d`
as a nonsign residue modulo `2 ^ (v₂(d + 1) + 1)`. Apart from `2`, `q` and `d`, the prime
factors of the base conductor lie within the admissibility cutoff. The ambient cyclotomic
level need not be minimal. -/
theorem hostSplitting_dyadicHost {B : ℝ} {a q d N n : ℕ} [NeZero N] {L : Type} [Field L]
    [NumberField L] [IsCyclotomicExtension {N} ℚ L] (h : IsAdmissibleAuxiliaryPair B a q d)
    (M : IntermediateField ℚ L) (h₂ : 2 ^ (n + 2) ∣ N)
    (hQ : ∀ p : ({q, d} : Finset ℕ), p.val ∣ N) (hn : multiplicity 2 (d + 1) ≤ n + 1)
    (hbase : ∀ p : ℕ, p.Prime → p ∣ Ideal.absNorm (abelianConductor ℚ M).finitePart →
      p ≠ 2 → p ≠ q → p ≠ d → (p : ℝ) ≤ B) :
    HostSplitting (dyadicHost M {q, d} h₂ hQ) := by
  have hn₂ : 2 ≤ n := by have := h.three_le_d_multiplicity; omega
  have hd₄ : d % 4 = 3 := by have := h.d_mod_eight; omega
  let E := dyadicHost M {q, d} h₂ hQ
  let v : ({q, d} : Finset ℕ) := ⟨d, by simp⟩
  let : IsCMField E := isCMField_dyadicHost M {q, d} h₂ hQ v h.d_prime hd₄
  refine ⟨(pow_dvd_pow 2 hn₂).trans (two_pow_dvd_realDegree_dyadicHost M {q, d} h₂ hQ), ?_⟩
  intro p hp hcond w hw
  rw [Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield E) E]
  refine h.ncard_primesOver_dyadicHost_eq_two M h₂ hQ hp.ne_zero ?_ hw
  rw [absNorm_abelianConductor_finitePart_dyadicHost M (by omega) h₂ hQ
    h.q_prime h.d_prime h.q_mod_four hd₄] at hcond
  by_cases hpd : p = d
  · exact .inl ⟨hpd, hn⟩
  by_cases hp₂ : p = 2
  · exact .inr (.inl hp₂)
  by_cases hpq : p = q
  · exact .inr (.inr (.inl hpq))
  have hpPow : ¬ p ∣ 2 ^ (n + 2) := fun hpow ↦
    hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpow))
  have hM : p ∣ Ideal.absNorm (abelianConductor ℚ M).finitePart := by
    simpa only [Nat.Prime.dvd_lcm hp, hpPow, Nat.prime_dvd_prime_iff_eq hp h.q_prime,
      Nat.prime_dvd_prime_iff_eq hp h.d_prime, hpq, hpd, false_or, or_false] using hcond
  exact .inr (.inr (.inr (hbase p hp hM hp₂ hpq hpd)))

end TauCeti.IsAdmissibleAuxiliaryPair

namespace TauCeti.FrobeniusRiesz

/-- At layer two or higher, a dyadic host with distinct auxiliary primes `q, d ≡ 3 mod 4`
has finite conductor divisible by `16 * q * d`. The base conductor may already contain one
or both auxiliary primes. -/
theorem sixteen_mul_dvd_conductor_dyadicHost {q d N n : ℕ} [NeZero N] {L : Type}
    [Field L] [NumberField L] [IsCyclotomicExtension {N} ℚ L]
    (M : IntermediateField ℚ L) (h₂ : 2 ^ (n + 2) ∣ N)
    (hQ : ∀ p : ({q, d} : Finset ℕ), p.val ∣ N) (hn : 2 ≤ n)
    (hq : q.Prime) (hd : d.Prime) (hq₄ : q % 4 = 3) (hd₄ : d % 4 = 3) (hqd : q ≠ d) :
    16 * q * d ∣ Ideal.absNorm (abelianConductor ℚ (dyadicHost M {q, d} h₂ hQ)).finitePart := by
  have hq₂ : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have hd₂ : Nat.Coprime 2 d := (Nat.coprime_primes Nat.prime_two hd).mpr (by omega)
  have hcop := (Nat.coprime_primes hq hd).mpr hqd
  rw [absNorm_abelianConductor_finitePart_dyadicHost M (by omega) h₂ hQ hq hd hq₄ hd₄, mul_assoc]
  apply ((hq₂.mul_right hd₂).pow_left 4).mul_dvd_of_dvd_of_dvd
  · exact (pow_dvd_pow 2 (by omega : 4 ≤ n + 2)).trans
      ((Nat.dvd_lcm_left ..).trans (Nat.dvd_lcm_left ..))
  · exact (hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..)).trans
      (Nat.dvd_lcm_right ..)

end TauCeti.FrobeniusRiesz
