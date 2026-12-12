/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.NumberTheory.PrimeCounting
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

open Finset
public section
namespace Nat

private theorem product_loss {S : Finset ℕ} (h : ∀ p ∈ S, Prime p) :
    1 - ∏ p ∈ S, (1 - (p : ℝ)⁻¹) ≤ ∑ p ∈ S, (p : ℝ)⁻¹ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hh := ih (fun q hq ↦ h q (mem_insert_of_mem hq))
    have hu : ∏ q ∈ S, (1 - (q : ℝ)⁻¹) ≤ 1 := by
      refine prod_le_one₀ ?_ (fun _ _ ↦ sub_le_self _ (by positivity))
      intro q hq
      have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast (h q (mem_insert_of_mem hq)).one_lt.le
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hq')
    rw [prod_insert hp, sum_insert hp]
    linarith only [hh, mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (p : ℝ)⁻¹)]

private theorem totient_loss {n : ℕ} (hn : 0 < n) :
    1 - (n.totient : ℝ) / n ≤ ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ := by
  have hh := congrArg (fun x : ℚ ↦ (x : ℝ)) (totient_eq_mul_prod_factors n)
  push_cast at hh
  rw [hh, mul_div_cancel_left₀ _ (by positivity)]
  exact product_loss fun _ hp ↦ prime_of_mem_primeFactors hp

private theorem odd_square_sum (S : Finset ℕ) {k : ℕ} (hk : 3 ≤ k)
    (hs : ∀ p ∈ S, k ≤ p ∧ p % 2 = 1) :
    (∑ p ∈ S, ((p : ℝ)⁻¹) ^ 2) ≤ 1 / (2 * ((k : ℝ) - 1)) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hn : S.Nonempty
  · let m := S.min' hn
    have hm : m ∈ S := S.min'_mem hn
    obtain ⟨hl, ho⟩ := hs m hm
    have h₁ : ∀ p ∈ S.erase m, m + 2 ≤ p ∧ p % 2 = 1 := by
      intro p hp
      obtain ⟨hne, hh⟩ := mem_erase.mp hp
      have hu : m ≤ p := S.min'_le p hh
      have hv := (hs p hh).2
      omega
    have hi := odd_square_sum (S.erase m) (by omega : 3 ≤ m + 2) h₁
    have hl' : (k : ℝ) ≤ m := by exact_mod_cast hl
    have hp : (0 : ℝ) < m := by linarith
    have he : (0 : ℝ) < m - 1 := by linarith
    rw [← add_sum_erase _ _ hm]
    refine (add_le_add_right hi _).trans ?_
    refine le_trans ?_ (one_div_le_one_div_of_le
      (by linarith : 0 < 2 * ((k : ℝ) - 1)) (by linarith : 2 * ((k : ℝ) - 1) ≤ 2 * (m - 1)))
    push_cast
    rw [show (m : ℝ) + 2 - 1 = m + 1 by ring]
    field_simp
    linarith
  rw [not_nonempty_iff_eq_empty.mp hn, sum_empty]
  exact one_div_nonneg.mpr (by linarith)
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hm

private theorem prime_square_sum (N : ℕ) :
    ∑ p ∈ primesLE N, ((p : ℝ)⁻¹) ^ 2 ≤ 1 / 2 := by
  have hu := odd_square_sum ((primesLE N).erase 2) (le_refl 3) (by
    intro p hp
    obtain ⟨hne, hh⟩ := mem_erase.mp hp
    have h := prime_of_mem_primesLE hh
    exact ⟨by have := h.two_le; omega, h.eq_two_or_odd.resolve_left hne⟩)
  norm_num only [Nat.cast_ofNat, show (1 : ℝ) / (2 * (3 - 1)) = 1 / 4 by norm_num] at hu
  by_cases h : 2 ∈ primesLE N
  · rw [← add_sum_erase _ _ h]
    norm_num
    simp only [inv_pow] at hu
    linarith
  rw [erase_eq_of_notMem h] at hu
  linarith

private theorem multiples_loss (p : ℕ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (if p ∣ n then (p : ℝ)⁻¹ else 0) ≤ N * ((p : ℝ)⁻¹) ^ 2 := by
  have he : (Ioc 0 N).filter (fun n ↦ p ∣ n) =
      (range N.succ).filter (fun n ↦ n ≠ 0 ∧ p ∣ n) := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_range]
    omega
  rw [← sum_filter, he, sum_const, Nat.card_multiples', nsmul_eq_mul]
  by_cases hp : p = 0
  · simp [hp]
  have h : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
    apply (le_div_iff₀ (by positivity : 0 < (p : ℝ))).mpr
    exact_mod_cast Nat.div_mul_le_self N p
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (p : ℝ)⁻¹)).trans_eq (by ring)

/-- Every positive integer prefix keeps at least one half of its mass under
the totient ratio. -/
theorem sum_totient_div_ge_half (N : ℕ) :
    (N : ℝ) / 2 ≤ ∑ n ∈ Ioc 0 N, (n.totient : ℝ) / n := by
  have hl (n : ℕ) (hn : n ∈ Ioc 0 N) :
      1 - (n.totient : ℝ) / n ≤ ∑ p ∈ primesLE N, if p ∣ n then (p : ℝ)⁻¹ else 0 := by
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
    rw [← sum_filter]
    refine (totient_loss hl).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity))
    intro p hp
    obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_primesLE.mpr ⟨(Nat.le_of_dvd hl hd).trans hu, h⟩, hd⟩
  have hh := sum_le_sum hl
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero, sum_comm] at hh
  have hb := hh.trans (sum_le_sum fun p _ ↦ multiples_loss p N)
  rw [← mul_sum] at hb
  linarith [mul_le_mul_of_nonneg_left (prime_square_sum N) (Nat.cast_nonneg (α := ℝ) N)]

private theorem abel_nonneg (f a : ℕ → ℝ)
    (hf : ∀ n : ℕ, 0 < n → 0 ≤ f n)
    (hd : ∀ n : ℕ, 0 < n → f (n + 1) ≤ f n)
    (ha : ∀ n : ℕ, 0 ≤ ∑ i ∈ Ioc 0 n, a i) (N : ℕ) :
    0 ≤ ∑ i ∈ Ioc 0 N, f i * a i := by
  suffices ∀ n : ℕ, f (n + 1) * (∑ i ∈ Ioc 0 n, a i) ≤ ∑ i ∈ Ioc 0 n, f i * a i from
    (mul_nonneg (hf _ (succ_pos N)) (ha N)).trans (this N)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    refine (mul_le_mul_of_nonneg_right (hd _ (succ_pos n)) (ha (n + 1))).trans ?_
    rw [sum_Ioc_succ_top (zero_le n), sum_Ioc_succ_top (zero_le n), mul_add]
    exact add_le_add_left ih _

/-- Decreasing nonnegative weights lose at most half of every initial sum.
No condition is imposed at zero. -/
theorem sum_le_two_mul_sum_mul_totient_div (f : ℕ → ℝ)
    (hf : ∀ n : ℕ, 0 < n → 0 ≤ f n)
    (hd : ∀ n : ℕ, 0 < n → f (n + 1) ≤ f n) (N : ℕ) :
    (∑ i ∈ Ioc 0 N, f i) ≤ 2 * ∑ i ∈ Ioc 0 N, f i * i.totient / i := by
  have ha (n : ℕ) : 0 ≤ ∑ i ∈ Ioc 0 n, (2 * ((i.totient : ℝ) / i) - 1) := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
    linarith [sum_totient_div_ge_half n]
  have hu := abel_nonneg f (fun i ↦ 2 * ((i.totient : ℝ) / i) - 1) hf hd ha N
  have he (i : ℕ) : f i * (2 * ((i.totient : ℝ) / i) - 1) =
      2 * (f i * i.totient / i) - f i := by ring
  simp only [he, sum_sub_distrib, ← mul_sum] at hu
  exact sub_nonneg.mp hu

/-- Inserting the factor φ(n)/n preserves summability and divergence for
nonnegative sequences decreasing on positive integers. -/
theorem summable_mul_totient_div_iff (f : ℕ → ℝ)
    (hf : ∀ n : ℕ, 0 < n → 0 ≤ f n)
    (hd : ∀ n : ℕ, 0 < n → f (n + 1) ≤ f n) :
    (Summable fun i : ℕ ↦ f i * i.totient / i) ↔ Summable f := by
  let g := fun i : ℕ ↦ f i * i.totient / i
  have hg (i : ℕ) : 0 ≤ g i := by
    rcases Nat.eq_zero_or_pos i with hi | hi
    · simp [g, hi]
    exact div_nonneg (mul_nonneg (hf i hi) (by positivity)) (by positivity)
  have he (N : ℕ) : (∑ i ∈ range N, f (i + 1)) = ∑ i ∈ Ioc 0 N, f i := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 N (c := 1)]
    congr 1
  constructor
  · intro hs
    rw [← summable_nat_add_iff 1]
    refine summable_of_sum_range_le (fun i ↦ hf _ (succ_pos i)) ?_ (c := 2 * ∑' i, g i)
    intro N
    rw [he]
    exact (sum_le_two_mul_sum_mul_totient_div f hf hd N).trans
      (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun i _ ↦ hg i)) (by norm_num))
  intro hs
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun i ↦ hg (i + 1)) ?_ ((summable_nat_add_iff 1).mpr hs)
  intro i
  have hi := hf _ (succ_pos i)
  apply (div_le_iff₀ (by positivity : 0 < ((i + 1 : ℕ) : ℝ))).mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast totient_le (i + 1)) hi

end Nat
