/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumberTheory.NumberField.ResidueDegree
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.RamificationInertia.Basic
import TauCeti.NumberTheory.NumberField.Ideal.LogNorm

/-!
# Ramification-weighted logarithmic prime sums

Above a rational prime `p`, the local weights `e(v/p) log(N v) / [K : ℚ]` add up to `log p`.
Thus a finite sum of local gains that depend only on the prime below the place can be computed
as a sum over rational primes, even when the heights or colengths defining the gains come from
an auxiliary number field. No Galois assumption on that field is needed.
Without the ramification factor, the degree-normalized sum over a finite set of places is bounded
by the log mass of the distinct rational primes below that set.

## References

* The application to the ledger of local gains, grouping a sum over places by the rational prime
  below each place, follows L. Alpöge's `Formalism.L2.GlobalTheoryTheory.Loss.unitRule_at` in
  [`PowFourLtCeilThresholdPrime.lean`][alpoege-rh], from his Lean formalization of the Riemann
  hypothesis for Dirichlet L-functions.

[alpoege-rh]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean
-/

public section

open Finset IsDedekindDomain NumberField

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- The ramification-weighted logarithmic norms of the primes above `p`, divided by the
field degree, sum to `log p`. -/
theorem finsum_ramificationIdx_mul_log_absNorm_div_finrank_eq_log {p : ℕ} (hp : p.Prime) :
    (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 K) | rationalPrimeBelow v = p},
      (v.asIdeal.ramificationIdx ℤ : ℝ) * Real.log v.asIdeal.absNorm / Module.finrank ℚ K) =
      Real.log p := by
  classical
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hP0 : P ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hp0
  have hP : P.IsPrime := (Ideal.span_singleton_prime hp0).mpr (Nat.prime_iff_prime_int.mp hp)
  have : P.IsMaximal := hP.isMaximal hP0
  let inst := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) P).fintype
  have hnorm : P.absNorm = p := by simp [P, Ideal.absNorm_span_singleton]
  have hdiv (v : HeightOneSpectrum (𝓞 K)) : rationalPrimeBelow v = p ↔
      v.asIdeal ∣ P.map (algebraMap ℤ (𝓞 K)) := by
    rw [← Ideal.liesOver_iff_dvd_map v.isPrime.ne_top, Ideal.liesOver_iff]
    constructor
    · intro h
      symm
      rw [under_eq_span_rationalPrimeBelow, h]
    · intro h
      rw [rationalPrimeBelow_def, ← h, hnorm]
  let e := (Equiv.subtypeEquivRight hdiv).trans (HeightOneSpectrum.equivPrimesOver (𝓞 K) hP0)
  let instFiber := Fintype.ofEquiv _ e.symm
  have hdeg : (∑ q : P.primesOver (𝓞 K),
      (q.val.ramificationIdx ℤ : ℝ) * q.val.inertiaDeg ℤ) = Module.finrank ℚ K := by
    exact_mod_cast (Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K)).trans
      (RingOfIntegers.rank K)
  have hsum : (∑ v : {v : HeightOneSpectrum (𝓞 K) // rationalPrimeBelow v = p},
      (v.val.asIdeal.ramificationIdx ℤ : ℝ) * v.val.asIdeal.inertiaDeg ℤ) =
      Module.finrank ℚ K := by
    rw [← hdeg]
    refine Fintype.sum_equiv e _ _ fun v ↦ ?_
    have he : (e v).val = v.val.asIdeal := HeightOneSpectrum.equivPrimesOver_apply _ hP0 _
    rw [he]
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, ← sum_div]
  calc
    _ = ((∑ v : {v : HeightOneSpectrum (𝓞 K) // rationalPrimeBelow v = p},
        (v.val.asIdeal.ramificationIdx ℤ : ℝ) * v.val.asIdeal.inertiaDeg ℤ) * Real.log p) /
          Module.finrank ℚ K := by
      rw [sum_mul]
      congr 1
      refine sum_congr rfl fun v _ ↦ ?_
      rw [absNorm_eq_rationalPrimeBelow_pow, v.property, Nat.cast_pow, Real.log_pow, mul_assoc]
    _ = _ := by
      have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := by
        exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
      rw [hsum, mul_comm, mul_div_cancel_right₀ _ hd]

/-- Reindex a finite sum of ramification-weighted logarithmic norms with a coefficient depending
only on the prime below the place. The sum uses every prime of `𝓞 K` lying over `S`. -/
theorem finsum_ramificationIdx_mul_log_absNorm_div_finrank_mul_comp_rationalPrimeBelow_eq_sum
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (g : ℕ → ℝ) :
    (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 K) | rationalPrimeBelow v ∈ S},
      (v.asIdeal.ramificationIdx ℤ : ℝ) * Real.log v.asIdeal.absNorm / Module.finrank ℚ K *
        g (rationalPrimeBelow v)) = ∑ p ∈ S, Real.log p * g p := by
  classical
  let b := fun v : HeightOneSpectrum (𝓞 K) ↦ rationalPrimeBelow v
  let f := fun v : HeightOneSpectrum (𝓞 K) ↦
    (v.asIdeal.ramificationIdx ℤ : ℝ) * Real.log v.asIdeal.absNorm / Module.finrank ℚ K
  have hfinite (p : ℕ) (hp : p ∈ (S : Set ℕ)) : (b ⁻¹' {p}).Finite := by
    have hprime := hS p hp
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hprime.ne_zero
    refine (primesDividing K (p : ℤ) hp0).finite_toSet.subset ?_
    intro v hv
    have heq : rationalPrimeBelow v = p := (Set.mem_preimage.trans Set.mem_singleton_iff).mp hv
    rw [Finset.mem_coe, mem_primesDividing, heq]
  calc
    _ = ∑ᶠ v ∈ ⋃ p ∈ (S : Set ℕ), b ⁻¹' {p}, f v * g (b v) := by
      have hset : {v : HeightOneSpectrum (𝓞 K) | rationalPrimeBelow v ∈ S} =
          ⋃ p ∈ (S : Set ℕ), b ⁻¹' {p} := by
        rw [Set.biUnion_preimage_singleton]
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, b]
      simp only [hset, b, f]
    _ = ∑ p ∈ S, ∑ᶠ v ∈ b ⁻¹' {p}, f v * g (b v) := by
      rw [finsum_mem_biUnion (Set.pairwiseDisjoint_fiber b _) S.finite_toSet hfinite,
        finsum_mem_coe_finset]
    _ = _ := by
      refine sum_congr rfl fun p hp ↦ ?_
      rw [finsum_mem_congr rfl (fun v hv ↦ congrArg (fun t ↦ f v * g t)
        (Set.mem_singleton_iff.mp hv)), ← finsum_mem_mul']
      · exact congrArg (· * g p) <|
          finsum_ramificationIdx_mul_log_absNorm_div_finrank_eq_log (K := K) (hS p hp)
      · exact hfinite p hp

/-- The sum of log norms of prime ideals in `S` is bounded by the field degree times the
logarithmic sum over the distinct rational primes below `S`. This counts a rational prime
only once even when several members of `S` lie above it. -/
theorem sum_log_absNorm_le_finrank_mul_sum_log_rationalPrimeBelow
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ v ∈ S, Real.log v.asIdeal.absNorm ≤
      (Module.finrank ℚ K : ℝ) * ∑ p ∈ S.image rationalPrimeBelow, Real.log p := by
  let P := S.image rationalPrimeBelow
  let n := ∏ p ∈ P, p
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
    exact prime_rationalPrimeBelow v
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p h ↦ (hp p h).ne_zero
  have hspan : Ideal.span {(n : 𝓞 K)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hn)
  calc
    _ ≤ Real.log (Ideal.span {(n : 𝓞 K)}).absNorm :=
      sum_log_absNorm_le_log_absNorm hspan S fun v hv ↦
        (v.asIdeal_dvd_span_natCast_iff n).mpr
          (Finset.dvd_prod_of_mem id (Finset.mem_image_of_mem _ hv))
    _ = _ := by
      rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Nat.cast_pow, Real.log_pow]
      have hnlog : Real.log n = ∑ p ∈ P, Real.log p := by
        rw [Nat.cast_prod, Real.log_prod fun p h ↦ Nat.cast_ne_zero.mpr (hp p h).ne_zero]
      rw [hnlog, mul_comm]

end TauCeti
