/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Algebra.Order.BigOperators.Ring.Multiset
import TauCeti.Algebra.Order.BigOperators.Sum.ByParts
public import TauCeti.NumberTheory.PrimeCounting.ReciprocalSquares
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Comparing sums with totient weights

For every nonnegative sequence decreasing on the positive integers, retaining
the fraction φ(n)/n of the n-th term preserves at least one half of every
initial sum. We first prove the estimate for unit weights. Counting multiples
bounds the mean loss by the sum of inverse squares over primes. A
finite summation by parts transfers the bound to all decreasing weights.

## References

* D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*,
  §1, the reduction for decreasing approximation functions.
-/

open Finset Filter
open scoped Topology
public section
namespace Nat

/-- The loss in the totient ratio is bounded by the sum of reciprocal prime divisors. -/
theorem one_sub_totient_div_le_sum_inv_primeFactors (n : ℕ) (hn : 0 < n) :
    1 - (n.totient : ℝ) / n ≤ ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ := by
  have hh := congrArg (fun x : ℚ ↦ (x : ℝ)) (totient_eq_mul_prod_factors n)
  push_cast at hh
  rw [hh, mul_div_cancel_left₀ _ (by positivity)]
  let s := n.primeFactors.val.map fun p : ℕ ↦ (p : ℝ)⁻¹
  have hb (t : ℝ) (ht : t ∈ s) : 0 ≤ t ∧ t ≤ 1 := by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ht
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by
      exact_mod_cast (prime_of_mem_primeFactors (show p ∈ n.primeFactors from hp)).one_lt.le)⟩
  have h := Multiset.one_sub_prod_map_one_sub_le_sum (s := s)
    (fun t ht ↦ (hb t ht).1) (fun t ht ↦ (hb t ht).2)
  simpa only [s, Multiset.map_map, Function.comp_def, Finset.prod, Finset.sum] using h

end Nat

namespace TauCeti

open Nat

private theorem sum_const_Ioc_zero (N : ℕ) (c : ℝ) :
    ∑ _i ∈ Ioc 0 N, c = N * c := by simp

private theorem multiples_loss (p : ℕ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (if p ∣ n then (p : ℝ)⁻¹ else 0) ≤ N * ((p : ℝ)⁻¹) ^ 2 := by
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
  by_cases hp : p = 0
  · simp [hp]
  have h : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
    apply (le_div_iff₀ (by positivity : 0 < (p : ℝ))).mpr
    exact_mod_cast Nat.div_mul_le_self N p
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (p : ℝ)⁻¹)).trans_eq (by ring)

/-- Every positive integer prefix keeps at least one half of its mass under
the totient ratio. -/
theorem div_two_le_sum_Ioc_totient_div (N : ℕ) :
    (N : ℝ) / 2 ≤ ∑ n ∈ Ioc 0 N, (n.totient : ℝ) / n := by
  have hl (n : ℕ) (hn : n ∈ Ioc 0 N) :
      1 - (n.totient : ℝ) / n ≤ ∑ p ∈ primesLE N, if p ∣ n then (p : ℝ)⁻¹ else 0 := by
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
    rw [← sum_filter]
    refine (one_sub_totient_div_le_sum_inv_primeFactors n hl).trans
      (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity))
    intro p hp
    obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_primesLE.mpr ⟨(Nat.le_of_dvd hl hd).trans hu, h⟩, hd⟩
  have hh := sum_le_sum hl
  rw [sum_sub_distrib, sum_const_Ioc_zero, sum_comm] at hh
  have hb := hh.trans (sum_le_sum fun p _ ↦ multiples_loss p N)
  rw [← mul_sum] at hb
  linarith [mul_le_mul_of_nonneg_left (sum_primesLE_inv_sq_le_half N) (Nat.cast_nonneg (α := ℝ) N)]

/-- Decreasing nonnegative weights lose at most half of every initial sum.
No condition is imposed at zero. -/
theorem sum_Ioc_le_two_mul_sum_Ioc_mul_totient_div (f : ℕ → ℝ)
    (hf : ∀ n : ℕ, 0 < n → 0 ≤ f n)
    (hd : ∀ n : ℕ, 0 < n → f (n + 1) ≤ f n) (N : ℕ) :
    (∑ i ∈ Ioc 0 N, f i) ≤ 2 * ∑ i ∈ Ioc 0 N, f i * i.totient / i := by
  have ha (n : ℕ) : 0 ≤ ∑ i ∈ Ioc 0 n, (2 * ((i.totient : ℝ) / i) - 1) := by
    rw [sum_sub_distrib, ← mul_sum, sum_const_Ioc_zero]
    linarith [div_two_le_sum_Ioc_totient_div n]
  have shift (v : ℕ → ℝ) (k : ℕ) :
      ∑ i ∈ range k, v (i + 1) = ∑ i ∈ Ioc 0 k, v i := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' v 0 k (c := 1),
      Finset.Ico_add_one_add_one_eq_Ioc]
  let v (i : ℕ) := 2 * ((i.totient : ℝ) / i) - 1
  have hp (k : ℕ) (_ : k ≤ N) : (∑ _i ∈ range k, (0 : ℝ)) ≤ ∑ i ∈ range k, v (i + 1) := by
    rw [shift v k]
    simpa [v] using ha k
  have hw := TauCeti.sum_range_smul_le_sum_range_smul (w := fun i ↦ f (i + 1)) hp
    (fun i _ ↦ hd (i + 1) (Nat.succ_pos i)) (hf _ (Nat.succ_pos _))
  have hu : 0 ≤ ∑ i ∈ Ioc 0 N, f i * v i := by
    rw [← shift (fun i ↦ f i * v i) N]
    simpa [smul_eq_mul] using hw
  dsimp only [v] at hu
  have he (i : ℕ) : f i * (2 * ((i.totient : ℝ) / i) - 1) =
      2 * (f i * i.totient / i) - f i := by ring
  simp only [he, sum_sub_distrib, ← mul_sum] at hu
  exact sub_nonneg.mp hu

private theorem nonneg_of_summable_totient_weight {f : ℕ → ℝ}
    (hd : ∀ n : ℕ, 0 < n → f (n + 1) ≤ f n)
    (hs : Summable fun i : ℕ ↦ f i * i.totient / i) {n : ℕ} (hn : 0 < n) :
    0 ≤ f n := by
  by_contra! hneg
  have he : ∀ᶠ i : ℕ in atTop, f n / 2 < f i * i.totient / i :=
    hs.tendsto_atTop_zero.eventually (lt_mem_nhds (by linarith : f n / 2 < 0))
  obtain ⟨K, hK⟩ := eventually_atTop.mp he
  obtain ⟨p, hp', hp⟩ := Nat.exists_infinite_primes (max K n)
  have hnp : n ≤ p := (le_max_right _ _).trans hp'
  have htail := antitoneOn_nat_Ici_of_succ_le (k := 1) hd hn hp.pos hnp
  have hratio : (1/2 : ℝ) ≤ (p.totient : ℝ)/p := by
    rw [Nat.totient_prime hp, le_div_iff₀ (by exact_mod_cast hp.pos : 0 < (p : ℝ))]
    push_cast [hp.one_lt.le]
    linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le]
  have h := hK p ((le_max_left _ _).trans hp')
  have ha := mul_le_mul_of_nonneg_right htail (by positivity : 0 ≤ (p.totient : ℝ)/p)
  have hb := mul_le_mul_of_nonpos_left hratio hneg.le
  rw [mul_div_assoc] at h
  linarith only [h, ha, hb]

/-- A nonincreasing real sequence on the positive integers is summable exactly when
its totient-weighted sequence is summable. The value at zero is unrestricted. -/
theorem summable_mul_totient_div_iff (f : ℕ → ℝ)
    (hd : ∀ n : ℕ, 0 < n → f (n + 1) ≤ f n) :
    (Summable fun i : ℕ ↦ f i * i.totient / i) ↔ Summable f := by
  constructor
  · intro hs
    have hf (i : ℕ) (hi : 0 < i) := nonneg_of_summable_totient_weight hd hs hi
    have hg (i : ℕ) : 0 ≤ f i * i.totient / i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp
      exact div_nonneg (mul_nonneg (hf i hi) (by positivity)) (by positivity)
    rw [← summable_nat_add_iff 1]
    refine summable_of_sum_range_le (fun i ↦ hf _ (succ_pos i)) ?_
      (c := 2 * ∑' i : ℕ, f i * i.totient / i)
    intro N
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 N (c := 1),
      Finset.Ico_add_one_add_one_eq_Ioc]
    exact (sum_Ioc_le_two_mul_sum_Ioc_mul_totient_div f hf hd N).trans
      (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun i _ ↦ hg i)) (by norm_num))
  · intro hs
    refine Summable.of_norm_bounded hs.abs fun i ↦ ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    rw [Real.norm_eq_abs, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_le i) (abs_nonneg _)

end TauCeti
