/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Hermite
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.Chebyshev.Basic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.NumberTheory.PrimeFactors.Bounds

/-!
# Discriminant bounds under restricted ramification

For an extension of number fields of degree `n`, the growth of the logarithmic root discriminant
is bounded by a sum over the allowed ramified primes of the base field and the logarithm of
`lcm(1, …, n)`. Over the rationals, allowing ramification only at primes dividing `m` gives a
bound linear in `log m` and the degree. This controls the height of a generating relative minimum
without knowing the field's discriminant.

The statements follow Luke Sernau et al., *abc-lean*, commit
`6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, `src/Lib/NumberField/Discriminant/Bounds.lean`
(`NumberField.IsUnramifiedOutside.log_rootDiscr_le`, `logDegreeRootDiscr_le` and
`natAbs_discr_le`). Here we use the ideal divisibility bound for Hermite's theorem.
-/

public section

open IsDedekindDomain Module NumberField Real

namespace TauCeti.NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-- The logarithmic root discriminant grows by at most the sum of the log norms of the
allowed ramified primes divided by the absolute base degree, plus the logarithm of the
least common multiple of the positive integers up to the relative degree. -/
theorem _root_.Finset.log_rootDiscr_le_of_forall_notMem_isUnramifiedIn [Algebra K L]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    log (rootDiscr L) ≤ log (rootDiscr K) +
      (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ K +
      log (Nat.lcmUpto (finrank K L)) := by
  have hs : ramifiedSupport K L ⊆ S :=
    fun v hv ↦ by_contra fun h ↦ notMem_ramifiedSupport_of_isUnramifiedIn (hS v h) hv
  have hd := natAbs_discr_dvd_absNorm_lcmUpto_mul_prod_mul_natAbs_discr_pow le_rfl hs
  rw [map_mul, Ideal.absNorm_span_natCast, RingOfIntegers.rank, map_prod] at hd
  have hv (v : HeightOneSpectrum (𝓞 K)) : 0 < Ideal.absNorm v.asIdeal :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  have hp := Finset.prod_pos (s := S) fun v _ ↦ hv v
  have hK := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hL := Int.natAbs_pos.mpr (discr_ne_zero L)
  have hm := Nat.lcmUpto_pos (finrank K L)
  have h := log_le_log (Nat.cast_pos.mpr hL : (0 : ℝ) < _)
    (Nat.cast_le.mpr (Nat.le_of_dvd (by positivity) hd))
  -- Expand the logarithm of the norm bound before dividing by the absolute degree.
  simp only [Nat.cast_pow, Nat.cast_mul, log_pow] at h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, Nat.cast_prod, log_prod (fun v _ ↦ (Nat.cast_pos.mpr (hv v)).ne')] at h
  simp only [rootDiscr_def, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [log_rpow (Nat.cast_pos.mpr hL), log_rpow (Nat.cast_pos.mpr hK),
    ← finrank_mul_finrank ℚ K L, Nat.cast_mul]
  have hk : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have hn : (0 : ℝ) < finrank K L := Nat.cast_pos.mpr finrank_pos
  field_simp
  linarith

variable (L) {m : ℕ}

/-- For a number field unramified outside the prime divisors of `m`, the log discriminant
per degree is at most the sum of their logarithms plus six times the degree. -/
theorem log_abs_discr_div_finrank_le_sum_log_add_of_isUnramifiedIn
    (hm : 0 < m) (h : ∀ p : ℕ, p.Prime → ¬ p ∣ m →
      Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)})) :
    log |(discr L : ℝ)| / finrank ℚ L ≤
      (∑ p ∈ m.primeFactors, log p) + 6 * (finrank ℚ L : ℝ) := by
  have hrel := (ramifiedSupport ℚ L).log_rootDiscr_le_of_forall_notMem_isUnramifiedIn
    (L := L) fun v hv P _ _ ↦ isUnramifiedAway_ramifiedSupport v hv P
  simp only [rootDiscr_rat, log_one, Module.finrank_self, Nat.cast_one, div_one, zero_add] at hrel
  rw [rootDiscr_def, Int.cast_abs, log_rpow (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero L))),
    inv_mul_eq_div] at hrel
  refine hrel.trans (add_le_add ?_ ?_)
  · -- The norms of the ramified primes of 𝓞 ℚ are distinct prime divisors of m.
    let f := fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal
    have hs : (ramifiedSupport ℚ L).image f ⊆ m.primeFactors := by
      intro p hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      have hp := Rat.HeightOneSpectrum.prime_absNorm_asIdeal v
      refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hm.ne'⟩
      by_contra hdiv
      refine notMem_ramifiedSupport_of_forall_ramificationIdx_eq_one (L := L) (v := v) ?_ hv
      rintro ⟨P, hP, hPv⟩
      exact Rat.HeightOneSpectrum.ramificationIdx_eq_one_of_absNorm_notMem_ramifiedPrimes v
        (fun hram ↦ (mem_ramifiedPrimes_iff.mp hram).2 (h _ hp hdiv)) P
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ ↦ log p) hs
      fun p hp _ ↦ log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    rwa [Finset.sum_image (Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn)] at hsum
  · rw [← Chebyshev.psi_eq_log_lcmUpto, mul_comm]
    exact (Chebyshev.psi_le_mul_log_four (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)).trans
        (by norm_num)) (Nat.cast_nonneg _))

/-- The discriminant term in the height bound for a generating relative minimum, including
the degree correction, is bounded in terms of the degree and the ramification modulus. -/
theorem mul_one_add_log_finrank_add_log_abs_discr_div_finrank_le_of_isUnramifiedIn
    (hm : 0 < m) (h : ∀ p : ℕ, p.Prime → ¬ p ∣ m →
      Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)})) :
    8 * (1 + log (finrank ℚ L)) + log |(discr L : ℝ)| / finrank ℚ L ≤
      log m + 14 * (finrank ℚ L : ℝ) := by
  have hn : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.mpr finrank_pos
  linarith [log_abs_discr_div_finrank_le_sum_log_add_of_isUnramifiedIn L hm h,
    Nat.sum_primeFactors_log_le m, log_le_sub_one_of_pos hn]

/-- An integral upper bound on the absolute discriminant of a number field unramified
outside the prime divisors of `m`. -/
theorem natAbs_discr_le_of_isUnramifiedIn
    (hm : 0 < m) (h : ∀ p : ℕ, p.Prime → ¬ p ∣ m →
      Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)})) :
    (discr L).natAbs ≤ (m * 3 ^ (6 * finrank ℚ L)) ^ finrank ℚ L := by
  have hn : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.mpr finrank_pos
  have hd := (log_abs_discr_div_finrank_le_sum_log_add_of_isUnramifiedIn L hm h).trans
    (add_le_add_left (Nat.sum_primeFactors_log_le m) _)
  have h3 : 1 ≤ log 3 := (le_log_iff_exp_le (by norm_num)).mpr exp_one_lt_three.le
  rw [← Nat.cast_le (α := ℝ), Nat.cast_natAbs, Int.cast_abs]
  push_cast
  rw [← log_le_log_iff (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero L))) (by positivity),
    log_pow, ← div_le_iff₀' hn]
  rw [log_mul (by positivity) (by positivity), log_pow, Nat.cast_mul, Nat.cast_ofNat]
  exact hd.trans (add_le_add_right (le_mul_of_one_le_right (by positivity) h3) _)

end TauCeti.NumberField
