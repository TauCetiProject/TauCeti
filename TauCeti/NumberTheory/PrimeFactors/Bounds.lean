/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.Chebyshev.Mertens

/-!
# Bounds for products and logarithmic sums over prime divisors

For every fixed `C ≥ 1` and `ε > 0`, the product `C ^ ω(n)` is at most `A n ^ ε`, with `A`
independent of the positive integer `n`, where `ω(n)` counts distinct prime divisors. This controls
finite Euler corrections whose local factors are uniformly bounded; the elementary argument
separates the finitely many primes for which `p ^ ε < C`. On `Re s ≥ 0`, each Euler factor
`1 - p⁻ˢ` at a prime divisor `p ∣ N` has norm at most `2 ≤ p`, giving the linear bound
`‖∏_{p ∣ N} (1 - p⁻ˢ)‖ ≤ N` for `N ≠ 0`.

On the logarithmic side, since `∏_{p ∣ n} p ≤ n` for `n ≠ 0`, the unweighted prime-divisor sum
satisfies `∑_{p ∣ n} log p ≤ log n`. Splitting the primes dividing `n` at the threshold `log n`
and bounding the primes below `log n` by Mertens' first theorem yields the explicit bound

`∑_{p ∣ n} log p / p ≤ log (log n) + (log 4 + 5)`

for all `n : ℕ` (with `n = 0, 1` holding via `n.primeFactors = ∅` and `Real.log 0 = 0`), where
only the `log (log n)` order of growth is asymptotically sharp. This controls the deleted-prime
contribution to logarithmic derivatives `-L'/L(s, χ)` of imprimitive Dirichlet `L`-functions.

## Main results

* `TauCeti.exists_pow_card_primeFactors_le_mul_rpow`: `C ^ ω(n) ≤ A n ^ ε` for `n ≠ 0`.
* `TauCeti.norm_prod_primeFactors_one_sub_cpow_neg_le`: `‖∏_{p ∣ N} (1 - p⁻ˢ)‖ ≤ N` for `N ≠ 0` and
  `Re s ≥ 0`.
* `Nat.sum_multiplicity_mul_log_le_log`: the log-weighted sum of prime multiplicities of `n`
  over any finite set of primes is at most `log N` for `n ≤ N`.
* `Nat.sum_primeFactors_log_le`, `Nat.sum_primeFactors_log_div_le`: elementary bounds
  `∑_{p ∣ n} log p ≤ log n` and `∑_{p ∣ n} log p / p ≤ log n / 2`.
* `Nat.sum_primeFactors_filter_ge_log_div_le`, `Nat.sum_primeFactors_filter_lt_log_div_le`:
  bounds above and below a threshold `X`.
* `Nat.sum_primeFactors_log_div_le_log_log_add`:
  `∑_{p ∣ n} log p / p ≤ log (log n) + (log 4 + 5)` for every `n : ℕ`.

## References

* H. Davenport, *Multiplicative Number Theory*, elementary divisor and imprimitive-character bounds.
* D. Koukoulopoulos, *The Distribution of Prime Numbers*, Theorem 3.4(a).
-/

public section

open Finset Filter

namespace TauCeti

/-- A fixed exponential of the number of distinct prime factors grows more slowly than any
positive power, uniformly over all positive integers. -/
theorem exists_pow_card_primeFactors_le_mul_rpow {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ A > 0, ∀ n : ℕ, n ≠ 0 → C ^ n.primeFactors.card ≤ A * (n : ℝ) ^ ε := by
  obtain ⟨P, hP⟩ := eventually_atTop.1 <|
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop C)
  refine ⟨C ^ P, pow_pos (lt_of_lt_of_le zero_lt_one hC) _, fun n hn ↦ ?_⟩
  have hsmall : (n.primeFactors.filter (· < P)).card ≤ P := by
    have hsub : n.primeFactors.filter (· < P) ⊆ range P :=
      fun _ hp ↦ mem_range.2 (mem_filter.1 hp).2
    simpa using card_le_card hsub
  have hprod : (∏ p ∈ n.primeFactors, (p : ℝ)) ≤ n := by
    simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))
  calc
    C ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, C := (prod_const C).symm
    _ ≤ ∏ p ∈ n.primeFactors, (if p < P then C else 1) * (p : ℝ) ^ ε := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ le_trans zero_le_one hC)
      intro p hp
      have hp1 : (1 : ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
      split_ifs with h
      · exact le_mul_of_one_le_right (le_trans zero_le_one hC)
          (Real.one_le_rpow hp1 hε.le)
      · simpa using hP p (by omega)
    _ = C ^ (n.primeFactors.filter (· < P)).card * (∏ p ∈ n.primeFactors, (p : ℝ)) ^ ε := by
      rw [prod_mul_distrib, ← prod_filter, prod_const, Real.finsetProd_rpow]
      exact fun _ _ ↦ Nat.cast_nonneg _
    _ ≤ C ^ P * (n : ℝ) ^ ε := by gcongr

/-- On the closed right half-plane `Re s ≥ 0`, the finite Euler-factor product
`∏ p ∈ N.primeFactors, (1 - p⁻ˢ)` for `N ≠ 0` has norm at most `N`, since each factor at a prime
`p ∣ N` has norm at most `1 + p^{-Re s} ≤ 2 ≤ p`. -/
theorem norm_prod_primeFactors_one_sub_cpow_neg_le {N : ℕ} [NeZero N] {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ N := by
  rw [norm_prod]
  calc ∏ p ∈ N.primeFactors, ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖
      ≤ ∏ p ∈ N.primeFactors, (p : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
        have hcpow : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
          rw [Complex.norm_natCast_cpow_of_pos hprime.pos, Complex.neg_re]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        calc ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
          _ ≤ 2 := by rw [norm_one]; linarith
          _ ≤ p := hp2
    _ = ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ N := by exact_mod_cast Nat.le_of_dvd (NeZero.pos N) (Nat.prod_primeFactors_dvd N)

end TauCeti

namespace Nat

/-- A finite sum of logarithmically weighted prime multiplicities of `n` is at most `log N`
for `n ≤ N`, including `n = 0` with the totalized multiplicity. Adapted from
`New.Selmer.sum_padicValNat_mul_log_le` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FitTwistsExist.lean#L63-L78). -/
theorem sum_multiplicity_mul_log_le_log (n : ℕ) (s : Finset Nat.Primes) {N : ℕ} (hn : n ≤ N) :
    ∑ p ∈ s, (multiplicity p.val n : ℝ) * Real.log p.val ≤ Real.log N := by
  let e : Nat.Primes ↪ ℕ := Function.Embedding.subtype Nat.Prime
  calc
    _ = ∑ p ∈ s.map e, (n.factorization p : ℝ) * Real.log p := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [Nat.multiplicity_eq_factorization p.prop]
        rfl
    _ ≤ ∑ p ∈ s.map e ∪ n.factorization.support, (n.factorization p : ℝ) * Real.log p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
    _ = Real.log n := by
      rw [Real.log_nat_eq_sum_factorization,
        Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (by simp)]
    _ ≤ _ := by
      rcases eq_or_ne n 0 with rfl | hn₀
      · simpa only [Nat.cast_zero, Real.log_zero] using Real.log_natCast_nonneg N
      · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn₀) (by exact_mod_cast hn)

/-- The sum of `log p` over the distinct prime divisors of `n` is at most `log n`. -/
theorem sum_primeFactors_log_le (n : ℕ) :
    ∑ p ∈ n.primeFactors, Real.log p ≤ Real.log n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : 0 < ∏ p ∈ n.primeFactors, (p : ℝ) :=
      prod_pos fun p hp ↦ mod_cast (prime_of_mem_primeFactors hp).pos
    have hprod : (∏ p ∈ n.primeFactors, (p : ℝ)) ≤ n := by
      simpa only [cast_prod] using (cast_le (α := ℝ)).mpr
        (le_of_dvd (pos_of_ne_zero hn) (prod_primeFactors_dvd n))
    rw [← Real.log_prod fun p hp ↦ mod_cast (prime_of_mem_primeFactors hp).ne_zero]
    exact Real.log_le_log hpos hprod

/-- Prime divisors `p ≥ X` of `n` contribute at most `log n / X` to `∑_{p ∣ n} log p / p` for
`X > 0`. -/
theorem sum_primeFactors_filter_ge_log_div_le (n : ℕ) {X : ℝ} (hX : 0 < X) :
    ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ X ≤ (p : ℝ)), Real.log p / p ≤ Real.log n / X := by
  calc ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ X ≤ (p : ℝ)), Real.log p / p
      ≤ ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ X ≤ (p : ℝ)), Real.log p / X := by
        refine sum_le_sum fun p hp ↦ ?_
        obtain ⟨hp_mem, hpX⟩ := mem_filter.mp hp
        exact div_le_div_of_nonneg_left
          (Real.log_nonneg (mod_cast (prime_of_mem_primeFactors hp_mem).one_lt.le)) hX hpX
    _ ≤ ∑ p ∈ n.primeFactors, Real.log p / X :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ ↦
          div_nonneg (Real.log_nonneg (mod_cast (prime_of_mem_primeFactors hp).one_lt.le)) hX.le
    _ = (∑ p ∈ n.primeFactors, Real.log p) / X := (sum_div _ _ _).symm
    _ ≤ Real.log n / X := div_le_div_of_nonneg_right (sum_primeFactors_log_le n) hX.le

/-- Elementary bound `∑_{p ∣ n} log p / p ≤ log n / 2` for every `n : ℕ`, using `p ≥ 2` on prime
divisors. -/
theorem sum_primeFactors_log_div_le (n : ℕ) :
    ∑ p ∈ n.primeFactors, Real.log p / p ≤ Real.log n / 2 := by
  have hfilt : n.primeFactors.filter (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ)) = n.primeFactors :=
    filter_eq_self.mpr fun p hp ↦ mod_cast (prime_of_mem_primeFactors hp).two_le
  simpa only [hfilt] using sum_primeFactors_filter_ge_log_div_le n zero_lt_two

/-- Prime divisors `p < X` of `n` contribute at most `log X + (log 4 + 4)` to `∑_{p ∣ n} log p / p`
for `X ≥ 1`, by Mertens' first theorem. -/
theorem sum_primeFactors_filter_lt_log_div_le (n : ℕ) {X : ℝ} (hX : 1 ≤ X) :
    ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < X), Real.log p / p ≤
      Real.log X + (Real.log 4 + 4) := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hsub : n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < X) ⊆
      (primesLE ⌊X⌋₊).filter (fun p : ℕ ↦ (p : ℝ) < X) := by
    intro p hp
    obtain ⟨hp_mem, hlt⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_primesLE.mpr ⟨(le_floor_iff hX0).mpr hlt.le,
      prime_of_mem_primeFactors hp_mem⟩, hlt⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_).trans
    (Chebyshev.sum_primesLE_filter_lt_log_div_le_log_add hX)
  exact div_nonneg (Real.log_nonneg (mod_cast
    (prime_of_mem_primesLE (mem_filter.mp hp).1).one_lt.le)) (cast_nonneg p)

/-- **Logarithmic prime-divisor bound.** For every `n : ℕ`,
`∑_{p ∣ n} log p / p ≤ log (log n) + (log 4 + 5)` (holding for `n = 0, 1` via `n.primeFactors = ∅`
and `Real.log 0 = 0`). -/
theorem sum_primeFactors_log_div_le_log_log_add (n : ℕ) :
    ∑ p ∈ n.primeFactors, Real.log p / p ≤ Real.log (Real.log n) + (Real.log 4 + 5) := by
  rcases lt_or_ge n 3 with hn | hn
  · interval_cases n
    · have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      simp only [primeFactors_zero, sum_empty, cast_zero, Real.log_zero]
      linarith
    · have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      simp only [primeFactors_one, sum_empty, cast_one, Real.log_one, Real.log_zero]
      linarith
    · have hlog2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hll2 : -Real.log 2 < Real.log (Real.log 2) := by
        simpa [one_div, Real.log_inv] using Real.log_lt_log (by norm_num) hlog2
      have h2 := sum_primeFactors_log_div_le 2
      push_cast at h2 ⊢
      linarith [Real.log_four_eq]
  · have hn3 : (3 : ℝ) ≤ n := mod_cast hn
    have hlog1 : 1 < Real.log n := (Real.lt_log_iff_exp_lt (by linarith)).mpr
      (Real.exp_one_lt_three.trans_le hn3)
    have hlog0 : 0 < Real.log n := zero_lt_one.trans hlog1
    rw [← sum_filter_add_sum_filter_not n.primeFactors (fun p : ℕ ↦ (p : ℝ) < Real.log n)]
    simp only [not_lt]
    have hlt := sum_primeFactors_filter_lt_log_div_le n hlog1.le
    have hge := (sum_primeFactors_filter_ge_log_div_le n hlog0).trans_eq (div_self hlog0.ne')
    linarith

end Nat
