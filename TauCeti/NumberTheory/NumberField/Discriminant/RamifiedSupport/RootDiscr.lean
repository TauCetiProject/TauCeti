/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Hermite
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr
import TauCeti.NumberTheory.NumberField.Discriminant.Tower

/-!
# The root discriminant of an extension unramified outside a finite set

Let `L / K` be an extension of number fields of degree `n` and `S` a finite set of nonzero primes
of `𝓞 K` outside which `L / K` is unramified. Then

  `log rd(L) ≤ log rd(K) + (∑_{v ∈ S} log N(v)) / [K : ℚ] + log lcm(1, …, n)`,

where `rd` is the root discriminant `NumberField.rootDiscr`. So the root discriminant of `L` is
bounded in terms of `K`, the primes of `S` and the degree `n` alone, and in particular not in
terms of the ramification indices or the different exponents above `S`: the wild bound for the
different absorbs the wild ramification into the factor `lcm(1, …, n)`, and
`lcm(1, …, n) ≤ 4 ^ n` (`Nat.lcmUpto_le_four_pow`). For `K = ℚ`, where `rd(ℚ) = 1`, and `S` the
primes dividing a positive integer `m`, the bound gives `log |d_L| / n ≤ log m + log lcm(1, …, n)`:
the discriminant of a number field unramified outside `m` is controlled by `m` and its degree.

The proof takes norms in the divisibility
`TauCeti.NumberField.differentIdeal_dvd_map_span_lcmUpto_mul_prod_of_ramifiedSupport_subset` of the
different, and applies the tower formula
`TauCeti.NumberField.rootDiscr_eq_mul_rpow_absNorm_differentIdeal`.

## Main results

* `TauCeti.NumberField.absNorm_differentIdeal_dvd_of_ramifiedSupport_subset`: the norm of the
  different of `L / K` divides `(lcm(1, …, n) ^ [K : ℚ] · ∏_{v ∈ S} N(v)) ^ n`.
* `TauCeti.NumberField.log_rootDiscr_le_of_isUnramifiedIn_of_not_mem`: the bound on the root
  discriminant displayed above.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter III, §2.
* L. Sernau, with Claude, *abc-lean*, GitHub repository `lsernau/abc-lean`, commit
  `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, 2026: `src/Lib/NumberField/Discriminant/Bounds.lean`
  (`NumberField.IsUnramifiedOutside.log_rootDiscr_le`), the source of the statement of the main
  theorem, which is followed here; the proof here goes through the wild bound on the exponents of
  the different.
-/

public section

open scoped NumberField
open IsDedekindDomain Module NumberField

namespace TauCeti.NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **The norm of the different under restricted ramification.** If every prime of `𝓞 K` ramified
in `L` lies in the finite set `S`, the absolute norm of the different of `L / K` divides
`(lcm(1, …, [L : K]) ^ [K : ℚ] · ∏_{v ∈ S} N(v)) ^ [L : K]`. -/
theorem absNorm_differentIdeal_dvd_of_ramifiedSupport_subset
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : ramifiedSupport K L ⊆ S) :
    (differentIdeal (𝓞 K) (𝓞 L)).absNorm ∣
      ((finrank K L).lcmUpto ^ finrank ℚ K * ∏ v ∈ S, v.asIdeal.absNorm) ^ finrank K L := by
  have := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd
    (differentIdeal_dvd_map_span_lcmUpto_mul_prod_of_ramifiedSupport_subset hS))
  rwa [Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L, map_mul,
    Ideal.absNorm_span_natCast, RingOfIntegers.rank, map_prod] at this

/-- **The root discriminant of an extension unramified outside a finite set.** Let `L / K` be an
extension of number fields of degree `n` and `S` a finite set of nonzero primes of `𝓞 K` such that
every prime of `𝓞 K` outside `S` is unramified in `𝓞 L`. Then
`log rd(L) ≤ log rd(K) + (∑_{v ∈ S} log N(v)) / [K : ℚ] + log lcm(1, …, n)`. -/
theorem log_rootDiscr_le_of_isUnramifiedIn_of_not_mem (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    Real.log (rootDiscr L) ≤ Real.log (rootDiscr K) +
      (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ K +
      Real.log (Nat.lcmUpto (finrank K L)) := by
  set k := finrank ℚ K
  set n := finrank K L
  set D := (differentIdeal (𝓞 K) (𝓞 L)).absNorm
  have hk : (0 : ℝ) < k := by exact_mod_cast finrank_pos (R := ℚ) (M := K)
  have hn : (0 : ℝ) < n := by exact_mod_cast finrank_pos (R := K) (M := L)
  have hdeg : (finrank ℚ L : ℝ) = k * n := by exact_mod_cast (finrank_mul_finrank ℚ K L).symm
  have hD : (0 : ℝ) < D := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr differentIdeal_ne_bot)
  have hv : ∀ v ∈ S, (0 : ℝ) < v.asIdeal.absNorm := fun v _ ↦ by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  have hl : (0 : ℝ) < n.lcmUpto := by exact_mod_cast n.lcmUpto_pos
  -- the norm bound `log D ≤ n · (k · log lcm(1, …, n) + ∑_{v ∈ S} log N(v))`
  have hlogD : Real.log D ≤
      n * (k * Real.log n.lcmUpto + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) := by
    have hdvd := absNorm_differentIdeal_dvd_of_ramifiedSupport_subset (L := L) fun v hv' ↦ by
      by_contra hvS
      exact notMem_ramifiedSupport_of_isUnramifiedIn (hS v hvS) hv'
    have hle : (D : ℝ) ≤ ((n.lcmUpto : ℝ) ^ k * ∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) ^ n := by
      exact_mod_cast Nat.le_of_dvd (pow_pos (Nat.mul_pos (pow_pos n.lcmUpto_pos _)
        (Finset.prod_pos fun v hv' ↦ by exact_mod_cast hv v hv')) _) hdvd
    refine (Real.log_le_log hD hle).trans_eq ?_
    rw [Real.log_pow, Real.log_mul (pow_pos hl _).ne' (Finset.prod_pos hv).ne', Real.log_pow,
      Real.log_prod fun v hv' ↦ (hv v hv').ne']
  rw [rootDiscr_eq_mul_rpow_absNorm_differentIdeal K L,
    Real.log_mul (zero_lt_one.trans_le (one_le_rootDiscr K)).ne' (Real.rpow_pos_of_pos hD _).ne',
    Real.log_rpow hD, hdeg, add_assoc, add_le_add_iff_left]
  calc ((k : ℝ) * n)⁻¹ * Real.log D
      ≤ ((k : ℝ) * n)⁻¹ * (n * (k * Real.log n.lcmUpto +
          ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal))) := by gcongr
    _ = (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / k + Real.log n.lcmUpto := by
      field_simp
      ring

end TauCeti.NumberField
