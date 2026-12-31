/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Group.Indicator

/-!
# Summability of nonnegative multiplicative functions

Let `g : ℕ → ℝ` be nonnegative and multiplicative on coprime arguments, with `g 1 = 1`, and
suppose that each local series `∑' e, g (p ^ e)` converges, to `1 + a p` say. Then the sum of `g`
over the `M`-smooth numbers is the finite Euler product `∏_{p < M} (1 + a p) ≤ exp (∑_{p < M} a p)`,
which bounds every partial sum of `g` over `1 ≤ n < M`, so `g` is summable as soon as `a` is
summable over the primes. When `g (p ^ k) = 0` for every prime `p` and `k ≥ 2`, `a p = g p`, and
`g` is summable as soon as its values at the primes are.

This is the convergence criterion behind singular series such as
`∑_q μ(q) c_q(N) / φ(q)³`, whose terms are bounded by such a function.

## Main results

* `TauCeti.sum_erase_zero_le_prod_primesBelow_tsum`: a partial sum of `g` over the positive
  elements of a finite set below `M` is at most the Euler product `∏_{p < M} ∑' e, g (p ^ e)`.
* `TauCeti.summable_of_summable_primes_tsum_pow_succ`: `g` is summable if the sums
  `∑' e, g (p ^ (e + 1))` over the proper prime powers are summable over the primes.
* `TauCeti.tsum_pow_eq_one_add_of_squarefree`: the local factor `∑' e, g (p ^ e)` is `1 + g p`.
* `TauCeti.summable_of_summable_primes_of_squarefree`: if moreover `g` vanishes at the prime
  powers `p ^ k` with `k ≥ 2`, `g` is summable if `g` restricted to the primes is.
* `TauCeti.prod_one_add_le_tsum`: conversely, if `g` is summable, the products `∏ (1 + g p)` over
  finite sets of primes are at most `∑' n, g n`.
-/

public section

open Finset

namespace TauCeti

/-- If `g 1 = 1` and `g` vanishes at the powers `p ^ k` with `k ≥ 2`, then the local factor
`∑' e, g (p ^ e)` is `1 + g p`. -/
theorem tsum_pow_eq_one_add_of_squarefree {R : Type*} [AddCommMonoidWithOne R]
    [TopologicalSpace R] {g : ℕ → R} {p : ℕ} (hg₁ : g 1 = 1)
    (hpow : ∀ {k : ℕ}, 2 ≤ k → g (p ^ k) = 0) : ∑' e, g (p ^ e) = 1 + g p := by
  rw [tsum_eq_sum (s := range 2) fun e he ↦ hpow (by simp at he; omega)]
  simp [sum_range_succ, hg₁]

/-- A finite partial sum of a nonnegative function on `ℕ`, multiplicative on coprime arguments,
with convergent local series, is dominated by an Euler product: if every element of `u` is below
`M`, then `∑_{n ∈ u, n ≠ 0} g n ≤ ∏_{p < M} ∑' e, g (p ^ e)`, the right side being the sum of `g`
over the `M`-smooth numbers. -/
theorem sum_erase_zero_le_prod_primesBelow_tsum {g : ℕ → ℝ} (hg₀ : ∀ n, 0 ≤ g n)
    (hmul : ∀ {m n}, m.Coprime n → g (m * n) = g m * g n)
    (hloc : ∀ {p : ℕ}, p.Prime → Summable fun e : ℕ ↦ g (p ^ e)) {u : Finset ℕ} {M : ℕ}
    (hu : ∀ n ∈ u, n < M) :
    ∑ n ∈ u.erase 0, g n ≤ ∏ p ∈ M.primesBelow, ∑' e, g (p ^ e) := by
  -- Multiplicativity gives `g 1 = g 1 ^ 2`; if `g 1 = 0`, then `g = 0`.
  obtain hg₁ | hg₁ : g 1 = 0 ∨ g 1 = 1 := by
    have h := hmul (Nat.coprime_one_left 1)
    rw [mul_one] at h
    rcases mul_eq_zero.1 (show g 1 * (g 1 - 1) = 0 by linear_combination -h) with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h)
  · have hg (n : ℕ) : g n = 0 := by simpa [hg₁] using hmul (Nat.coprime_one_right n)
    simpa only [hg, sum_const_zero] using
      prod_nonneg fun p _ ↦ tsum_nonneg fun e ↦ hg₀ (p ^ e)
  have hsum : ∀ {p : ℕ}, p.Prime → Summable fun e : ℕ ↦ ‖g (p ^ e)‖ := fun {p} hp ↦
    (hloc hp).congr fun e ↦ (Real.norm_of_nonneg (hg₀ _)).symm
  have hsmooth : HasSum (M.smoothNumbers.indicator g) (∏ p ∈ M.primesBelow, ∑' e, g (p ^ e)) :=
    hasSum_subtype_iff_indicator.1
      (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hg₁ hmul hsum M).2
  refine (sum_congr rfl fun n hn ↦ ?_).trans_le
    (sum_le_hasSum _ (fun n _ ↦ Set.indicator_nonneg (fun n _ ↦ hg₀ n) n) hsmooth)
  rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero (ne_of_mem_erase hn))
    (hu n (mem_of_mem_erase hn)))]

/-- A nonnegative function on `ℕ`, multiplicative on coprime arguments, with `g 1 = 1`, is
summable as soon as each local series `∑' e, g (p ^ e)` converges and the sums
`∑' e, g (p ^ (e + 1))` of its values at the proper prime powers are summable over the primes. -/
theorem summable_of_summable_primes_tsum_pow_succ {g : ℕ → ℝ} (hg₀ : ∀ n, 0 ≤ g n)
    (hg₁ : g 1 = 1) (hmul : ∀ {m n}, m.Coprime n → g (m * n) = g m * g n)
    (hloc : ∀ {p : ℕ}, p.Prime → Summable fun e : ℕ ↦ g (p ^ e))
    (hprime : Summable fun p : Nat.Primes ↦ ∑' e, g ((p : ℕ) ^ (e + 1))) : Summable g := by
  set a : ℕ → ℝ := fun p ↦ ∑' e, g (p ^ (e + 1))
  have ha₀ (p : ℕ) : 0 ≤ a p := tsum_nonneg fun e ↦ hg₀ _
  have hind : Summable ({p : ℕ | p.Prime}.indicator a) :=
    (summable_subtype_iff_indicator (s := {p : ℕ | p.Prime})).1 hprime
  refine summable_of_sum_le hg₀ (c := g 0 + Real.exp (∑' n, {p : ℕ | p.Prime}.indicator a n))
    fun u ↦ ?_
  set M := u.sup id + 1
  -- The finite Euler product over the primes below `M` dominates the sum over `u \ {0}`.
  have h₁ : ∑ n ∈ u.erase 0, g n ≤ ∏ p ∈ M.primesBelow, ∑' e, g (p ^ e) :=
    sum_erase_zero_le_prod_primesBelow_tsum hg₀ hmul hloc fun n hn ↦
      Nat.lt_succ_of_le (le_sup (f := id) hn)
  have h₂ : ∏ p ∈ M.primesBelow, ∑' e, g (p ^ e) ≤
      Real.exp (∑' n, {p : ℕ | p.Prime}.indicator a n) := by
    calc ∏ p ∈ M.primesBelow, ∑' e, g (p ^ e)
        = ∏ p ∈ M.primesBelow, (1 + a p) :=
          prod_congr rfl fun p hp ↦ by
            rw [(hloc (Nat.prime_of_mem_primesBelow hp)).tsum_eq_zero_add, pow_zero, hg₁]
      _ ≤ Real.exp (∑ p ∈ M.primesBelow, a p) := Real.prod_one_add_le_exp_sum _ ha₀
      _ = Real.exp (∑ n ∈ range M, {p : ℕ | p.Prime}.indicator a n) := by
          simp only [Nat.primesBelow, sum_filter, Set.indicator_apply, Set.mem_ofPred_eq]
      _ ≤ _ := Real.exp_le_exp.2 <| hind.sum_le_tsum _ fun n _ ↦
          Set.indicator_nonneg (fun n _ ↦ ha₀ n) n
  rcases em (0 ∈ u) with h0 | h0
  · rw [← add_sum_erase _ _ h0]
    linarith
  · rw [← erase_eq_of_notMem h0]
    linarith [hg₀ 0]

/-- A nonnegative function on `ℕ`, multiplicative on coprime arguments, with `g 1 = 1` and
vanishing at the prime powers `p ^ k` with `k ≥ 2`, is summable as soon as its values at the
primes are summable. -/
theorem summable_of_summable_primes_of_squarefree {g : ℕ → ℝ} (hg₀ : ∀ n, 0 ≤ g n)
    (hg₁ : g 1 = 1) (hmul : ∀ {m n}, m.Coprime n → g (m * n) = g m * g n)
    (hpow : ∀ {p k : ℕ}, p.Prime → 2 ≤ k → g (p ^ k) = 0)
    (hprime : Summable fun p : Nat.Primes ↦ g p) : Summable g := by
  refine summable_of_summable_primes_tsum_pow_succ hg₀ hg₁ hmul (fun {p} hp ↦
    summable_of_ne_finset_zero (s := range 2) fun e he ↦ hpow hp (by simp at he; omega))
    (hprime.congr fun p ↦ ?_)
  rw [tsum_eq_single 0 fun e he ↦ hpow p.prop (by omega), zero_add, pow_one]

/-- For a nonnegative summable function on `ℕ`, multiplicative on coprime arguments, with `g 1 = 1`,
the product over finitely many primes of the first two terms `1 + g p` of the local series is at
most the sum of the function. -/
theorem prod_one_add_le_tsum {g : ℕ → ℝ} (hg₀ : ∀ n, 0 ≤ g n) (hg₁ : g 1 = 1)
    (hmul : ∀ {m n}, m.Coprime n → g (m * n) = g m * g n) (hsum : Summable g)
    (T : Finset Nat.Primes) : ∏ p ∈ T, (1 + g p) ≤ ∑' n, g n := by
  have hloc {p : ℕ} (hp : p.Prime) : Summable fun e : ℕ ↦ g (p ^ e) :=
    hsum.comp_injective (Nat.pow_right_injective hp.two_le)
  have hfac (p : Nat.Primes) : 1 + g p ≤ ∑' e : ℕ, g (p ^ e) := by
    simpa [sum_range_succ, hg₁] using (hloc p.prop).sum_le_tsum (range 2) fun e _ ↦ hg₀ _
  let val : Nat.Primes ↪ ℕ := ⟨fun p ↦ p, Nat.Primes.coe_nat_injective⟩
  -- the sum of `g` over the numbers all of whose prime factors lie in `T`
  have hprod := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum hg₁ hmul
    (fun {p} hp ↦ (hloc hp).congr fun e ↦ (Real.norm_of_nonneg (hg₀ _)).symm)
    (T.map val)).2
  rw [filter_true_of_mem fun p hp ↦ by
    obtain ⟨q, -, rfl⟩ := mem_map.mp hp
    exact q.prop, prod_map] at hprod
  calc ∏ p ∈ T, (1 + g p) ≤ ∏ p ∈ T, ∑' e : ℕ, g (p ^ e) :=
        prod_le_prod₀ (fun p _ ↦ by linarith [hg₀ p]) fun p _ ↦ hfac p
    _ ≤ ∑' n, g n := hprod.tsum_eq.symm.trans_le (hsum.tsum_subtype_le _ _ hg₀)

end TauCeti
