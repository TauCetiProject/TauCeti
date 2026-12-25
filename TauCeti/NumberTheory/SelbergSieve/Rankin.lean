/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SelbergSieve.Legendre
public import TauCeti.NumberTheory.SieveDimension.Logarithmic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Rankin bounds for the sieve of Eratosthenes

For a bounding sieve with prime product `P` and density `ν`, the finite Euler product
`∏_{p ∣ P} (1 + ν(p) p^a)` controls both the sum of `d ν(d)` up to a cutoff `x` and the sum of
`ν(d)` above it. Combining the ranges with weight `min d x` bounds the error in Legendre's
sieve when the divisibility sums vanish for `d > x`, the absolute remainders are at most
`c d ν(d)` for `d ≤ x`, and the approximate mass satisfies `|X| ≤ M x`.

With a logarithmic sieve dimension bound of exponent `κ` for a majorant of the prime
densities up to `z`, the choice `a = 1 / log z` gives an error of order
`max c M · x (log z)^κ exp(−log x / log z)` uniformly for `x > 0` and `z ≥ exp 1` when all
sifting primes are at most `z` and belong to the set on which the majorant is controlled.

The cutoff is a hypothesis on divisibility sums. An integer sample bounded by `x` can have
a residue label larger than `x`. The mass bound also concerns the supplied approximate mass,
which can differ from the total weight even at divisor one.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, Chapter 11, §§11.3–11.4,
  Lemmas 11.7–11.8, Theorem 11.9 and Exercises 11.6.1 and 11.6.3.
-/

public section

open Finset Real

namespace BoundingSieve

variable (s : BoundingSieve) {x σ a c M : ℝ}

/-- The finite Euler product of the sieve density tilted by an arbitrary real power.
At exponent zero this is the sum of the densities of all divisors of the sifting product. -/
theorem sum_nu_mul_rpow_eq_prod (a : ℝ) :
    ∑ d ∈ s.prodPrimes.divisors, s.nu d * (d : ℝ) ^ a =
      ∏ p ∈ s.prodPrimes.primeFactors, (1 + s.nu p * (p : ℝ) ^ a) := by
  let f : ArithmeticFunction ℝ := ⟨fun d ↦ s.nu d * (d : ℝ) ^ a, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f, s.nu_mult.map_one], fun {m n} h ↦ ?_⟩
    simp only [f, ArithmeticFunction.coe_mk, s.nu_mult.map_mul_of_coprime h, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), mul_mul_mul_comm]
  simpa only [f, ArithmeticFunction.coe_mk] using
    (hf.prodPrimeFactors_one_add_of_squarefree s.prodPrimes_squarefree).symm

/-- Rankin's bound for the weighted divisor count up to and including `x`. The tilt `1 - σ`
can be negative. -/
theorem sum_mul_nu_le_rpow_mul_prod (hx : 0 ≤ x) (hσ : 0 ≤ σ) :
    ∑ d ∈ s.prodPrimes.divisors with ((d : ℕ) : ℝ) ≤ x, (d : ℝ) * s.nu d ≤
      x ^ σ * ∏ p ∈ s.prodPrimes.primeFactors, (1 + s.nu p * (p : ℝ) ^ (1 - σ)) := by
  rw [← s.sum_nu_mul_rpow_eq_prod, mul_sum, sum_filter]
  refine sum_le_sum fun d hd ↦ ?_
  have hν := s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hd)
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
  split_ifs with h
  · calc
      _ = (d : ℝ) ^ σ * (s.nu d * (d : ℝ) ^ (1 - σ)) := by
        rw [mul_left_comm, ← Real.rpow_add hd0, add_sub_cancel, Real.rpow_one, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd0.le h hσ) (by positivity)
  · positivity

/-- Rankin's bound for the density of the divisors strictly above `x`. -/
theorem sum_nu_le_rpow_mul_prod (hx : 0 < x) (ha : 0 ≤ a) :
    ∑ d ∈ s.prodPrimes.divisors with x < ((d : ℕ) : ℝ), s.nu d ≤
      x ^ (-a) * ∏ p ∈ s.prodPrimes.primeFactors, (1 + s.nu p * (p : ℝ) ^ a) := by
  rw [← s.sum_nu_mul_rpow_eq_prod, mul_sum, sum_filter]
  refine sum_le_sum fun d hd ↦ ?_
  have hν := s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hd)
  split_ifs with h
  · rw [mul_left_comm, Real.rpow_neg hx.le]
    exact le_mul_of_one_le_right hν.le
      ((one_le_inv_mul₀ (by positivity)).2 (Real.rpow_le_rpow hx.le h.le ha))
  · positivity

/-- If the approximate mass has magnitude at most `M x`, then a bound `c d ν(d)` for the
absolute remainders up to `x` and vanishing divisibility sums above `x` give a bound by
`max c M` times the truncated first moment of the density. -/
theorem sum_abs_rem_le_mul_sum_min_mul_nu (hx : 0 ≤ x) (hX : |s.totalMass| ≤ M * x)
    (hrem : ∀ d, d ∣ s.prodPrimes → (d : ℝ) ≤ x → |s.rem d| ≤ c * d * s.nu d)
    (hcut : ∀ d, d ∣ s.prodPrimes → x < (d : ℝ) → s.multSum d = 0) :
    ∑ d ∈ s.prodPrimes.divisors, |s.rem d| ≤
      max c M * ∑ d ∈ s.prodPrimes.divisors, min (d : ℝ) x * s.nu d := by
  rw [mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  have hdP := Nat.dvd_of_mem_divisors hd
  have hν := s.nu_pos_of_dvd_prodPrimes hdP
  rcases le_or_gt (d : ℝ) x with h | h
  · rw [min_eq_left h, ← mul_assoc]
    exact (hrem d hdP h).trans (by gcongr; exact le_max_left _ _)
  · calc
      |s.rem d| = s.nu d * |s.totalMass| := by
        rw [rem, hcut d hdP h]
        simp [abs_mul, abs_of_pos hν]
      _ ≤ s.nu d * (max c M * x) :=
        mul_le_mul_of_nonneg_left
          (hX.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)) hν.le
      _ = _ := by rw [min_eq_right h.le]; ring

/-- A joint Rankin bound for the two parts of the divisor sum. Divisors at most `x` have
weight `d ν(d)` and larger divisors have weight `x ν(d)`. -/
theorem sum_min_mul_nu_le_rpow_mul_prod (hx : 0 ≤ x) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) :
    ∑ d ∈ s.prodPrimes.divisors, min (d : ℝ) x * s.nu d ≤
      x ^ σ * ∏ p ∈ s.prodPrimes.primeFactors, (1 + s.nu p * (p : ℝ) ^ (1 - σ)) := by
  rw [← s.sum_nu_mul_rpow_eq_prod, mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  have hν := s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hd)
  have hm : 0 ≤ min (d : ℝ) x := by positivity
  rw [mul_left_comm, mul_comm _ (s.nu d)]
  exact mul_le_mul_of_nonneg_left
    (Real.le_rpow_mul_rpow_of_le_of_le hm (min_le_right _ _) (min_le_left _ _) hσ hσ') hν.le

/-- Under the mass, remainder and cutoff hypotheses, any upper bound `B` on the truncated
first moment of the density gives a Legendre error bound of `max c M * B`. -/
theorem abs_siftedSum_sub_totalMass_mul_prod_le_mul_of_sum_min_mul_nu_le
    {B : ℝ} (hx : 0 < x) (hX : |s.totalMass| ≤ M * x)
    (hrem : ∀ d, d ∣ s.prodPrimes → (d : ℝ) ≤ x → |s.rem d| ≤ c * d * s.nu d)
    (hcut : ∀ d, d ∣ s.prodPrimes → x < (d : ℝ) → s.multSum d = 0)
    (hB : ∑ d ∈ s.prodPrimes.divisors, min (d : ℝ) x * s.nu d ≤ B) :
    |s.siftedSum - s.totalMass * ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)| ≤
      max c M * B := by
  have hM := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hX) hx
  exact s.abs_siftedSum_sub_totalMass_mul_prod_le_sum_abs_rem.trans <|
    (s.sum_abs_rem_le_mul_sum_min_mul_nu hx.le hX hrem hcut).trans <|
      mul_le_mul_of_nonneg_left hB (le_max_of_le_right hM)

/-- **The sieve of Eratosthenes with a divisor cutoff.** If divisibility sums vanish above
`x`, then a single tilted Euler product bounds the absolute error, with coefficient
`max c M` for the local error constant `c` and the mass constant `M`. -/
theorem abs_siftedSum_sub_totalMass_mul_prod_le_mul_rpow_mul_prod
    (hx : 0 < x) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) (hX : |s.totalMass| ≤ M * x)
    (hrem : ∀ d, d ∣ s.prodPrimes → (d : ℝ) ≤ x → |s.rem d| ≤ c * d * s.nu d)
    (hcut : ∀ d, d ∣ s.prodPrimes → x < (d : ℝ) → s.multSum d = 0) :
    |s.siftedSum - s.totalMass * ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)| ≤
      max c M * x ^ σ * ∏ p ∈ s.prodPrimes.primeFactors,
        (1 + s.nu p * (p : ℝ) ^ (1 - σ)) := by
  rw [mul_assoc]
  exact s.abs_siftedSum_sub_totalMass_mul_prod_le_mul_of_sum_min_mul_nu_le hx hX hrem hcut
    (s.sum_min_mul_nu_le_rpow_mul_prod hx.le hσ hσ')

end BoundingSieve

namespace TauCeti.HasLogSieveDimension

variable {P : Set ℕ} {g : ℕ → ℝ} {κ C : ℝ}

/-- A logarithmic dimension bound for a nonnegative majorant controls the truncated first
moment uniformly in the sieve and the cutoff. The sieve can omit any of the selected primes
up to `z` and its densities need only be bounded above by `g` there. -/
theorem exists_sum_min_mul_nu_le (h : HasLogSieveDimension P g κ C)
    (hg : ∀ p ∈ P, p.Prime → 0 ≤ g p) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℝ, exp 1 ≤ z → ∀ s : BoundingSieve,
      (∀ p ∈ s.prodPrimes.primeFactors, p ∈ P ∧ (p : ℝ) ≤ z ∧ s.nu p ≤ g p) →
      ∀ x : ℝ, 0 < x →
        ∑ d ∈ s.prodPrimes.divisors, min (d : ℝ) x * s.nu d ≤
          K * x * log z ^ κ * exp (-log x / log z) := by
  classical
  obtain ⟨K, hK, hprod⟩ := h.exists_prod_one_add_mul_rpow_le fun p hp hprime ↦
    (neg_nonpos.mpr (exp_pos _).le).trans (hg p hp hprime)
  refine ⟨K, hK, fun z hz s hs x hx ↦ ?_⟩
  have hz2 : 2 ≤ z := by linarith [Real.add_one_le_exp 1]
  have hl : 1 ≤ log z := (le_log_iff_exp_le (by linarith : 0 < z)).2 hz
  have hl0 : 0 < log z := zero_lt_one.trans_le hl
  have hσ := sub_nonneg.mpr ((div_le_one hl0).2 hl)
  have hr := s.sum_min_mul_nu_le_rpow_mul_prod hx.le hσ (sub_le_self _ (by positivity))
  rw [sub_sub_cancel] at hr
  refine hr.trans ((mul_le_mul_of_nonneg_left (le_trans ?_ (hprod z hz2))
    (by positivity)).trans_eq ?_)
  · refine prod_mono_of_subset_of_one_le₀ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpP, hpz, _⟩ := hs p hp
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨Nat.le_floor hpz, Nat.prime_of_mem_primeFactors hp⟩, hpP⟩
    · intro p hp
      have := s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_primeFactors hp)
      positivity
    · intro p hp
      gcongr
      exact (hs p hp).2.2
    · intro p hp _
      obtain ⟨hp, hpP⟩ := mem_filter.mp hp
      have := hg p hpP (Nat.mem_primesLE.mp hp).2
      exact le_add_of_nonneg_right (by positivity)
  · have hexp : log x * (1 - 1 / log z) = log x + -log x / log z := by ring
    simp only [Real.rpow_def_of_pos hx, hexp, exp_add, exp_log hx]
    ring

/-- **Weighted divisor count under logarithmic dimension** (Kedlaya, Lemma 11.7).
The upper cutoff includes divisors equal to `x`. -/
theorem exists_sum_mul_nu_le (h : HasLogSieveDimension P g κ C)
    (hg : ∀ p ∈ P, p.Prime → 0 ≤ g p) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℝ, exp 1 ≤ z → ∀ s : BoundingSieve,
      (∀ p ∈ s.prodPrimes.primeFactors, p ∈ P ∧ (p : ℝ) ≤ z ∧ s.nu p ≤ g p) →
      ∀ x : ℝ, 0 < x →
        ∑ d ∈ s.prodPrimes.divisors with ((d : ℕ) : ℝ) ≤ x, (d : ℝ) * s.nu d ≤
          K * x * log z ^ κ * exp (-log x / log z) := by
  obtain ⟨K, hK, hbound⟩ := h.exists_sum_min_mul_nu_le hg
  refine ⟨K, hK, fun z hz s hs x hx ↦ le_trans ?_ (hbound z hz s hs x hx)⟩
  rw [sum_filter]
  refine sum_le_sum fun d hd ↦ ?_
  have := s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hd)
  split_ifs with hdx
  · rw [min_eq_left hdx]
  · positivity

/-- **Divisor-density tail under logarithmic dimension** (Kedlaya, Lemma 11.8).
The cutoff may be scaled by any fixed `L > 0`. Taking `L = 1` gives the tail above `x`.
The bound saves one power of `log z` compared with the estimate in Lemma 11.8. -/
theorem exists_sum_nu_le (h : HasLogSieveDimension P g κ C)
    (hg : ∀ p ∈ P, p.Prime → 0 ≤ g p) {L : ℝ} (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℝ, exp 1 ≤ z → ∀ s : BoundingSieve,
      (∀ p ∈ s.prodPrimes.primeFactors, p ∈ P ∧ (p : ℝ) ≤ z ∧ s.nu p ≤ g p) →
      ∀ x : ℝ, 0 < x →
        ∑ d ∈ s.prodPrimes.divisors with L * x < ((d : ℕ) : ℝ), s.nu d ≤
          K * log z ^ κ * exp (-log x / log z) := by
  obtain ⟨K, hK, hbound⟩ := h.exists_sum_min_mul_nu_le hg
  have hmin : 0 < min L 1 := by positivity
  refine ⟨K / min L 1, by positivity, fun z hz s hs x hx ↦ ?_⟩
  apply le_of_mul_le_mul_left _ (mul_pos hmin hx)
  refine le_trans ?_ ((hbound z hz s hs x hx).trans_eq ?_)
  · rw [sum_filter, mul_sum]
    refine sum_le_sum fun d hd ↦ ?_
    have hν := s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hd)
    split_ifs with hdx
    · apply mul_le_mul_of_nonneg_right _ hν.le
      rw [min_mul_of_nonneg _ _ hx.le, one_mul]
      exact min_le_min_right _ hdx.le
    · rw [mul_zero]
      positivity
  · field_simp

/-- **Eratosthenes estimate under logarithmic dimension.** The constant is uniform in the
population, the sieve, and the cutoffs. The local remainder and mass constants enter only
through their maximum. -/
theorem exists_abs_siftedSum_sub_totalMass_mul_prod_le (h : HasLogSieveDimension P g κ C)
    (hg : ∀ p ∈ P, p.Prime → 0 ≤ g p) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℝ, exp 1 ≤ z → ∀ s : BoundingSieve,
      (∀ p ∈ s.prodPrimes.primeFactors, p ∈ P ∧ (p : ℝ) ≤ z ∧ s.nu p ≤ g p) →
      ∀ x c M : ℝ, 0 < x → |s.totalMass| ≤ M * x →
        (∀ d, d ∣ s.prodPrimes → (d : ℝ) ≤ x → |s.rem d| ≤ c * d * s.nu d) →
        (∀ d, d ∣ s.prodPrimes → x < (d : ℝ) → s.multSum d = 0) →
        |s.siftedSum - s.totalMass * ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)| ≤
          max c M * (K * x * log z ^ κ * exp (-log x / log z)) := by
  obtain ⟨K, hK, hbound⟩ := h.exists_sum_min_mul_nu_le hg
  refine ⟨K, hK, fun z hz s hs x c M hx hX hrem hcut ↦ ?_⟩
  exact s.abs_siftedSum_sub_totalMass_mul_prod_le_mul_of_sum_min_mul_nu_le hx hX hrem hcut
    (hbound z hz s hs x hx)

end TauCeti.HasLogSieveDimension
