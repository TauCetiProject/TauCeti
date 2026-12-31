/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Prime.Int

/-!
# Finite sums and products over prime powers

The prime powers `1 ≤ n ≤ N` are precisely the powers `p ^ k` with `p ≤ N` prime and
`1 ≤ k ≤ Nat.log p N`. Consequently, a finite product or sum over the prime powers in `[1, N]` —
or over all `n ∈ Icc 1 N` for a function supported on the prime powers in `[1, N]` — can be
regrouped by the prime base. This is the finite cutoff identity used to compare partial sums of a
Dirichlet series supported on prime powers with finite products over primes.

For each prime `p ≤ N`, the first omitted power `p ^ (Nat.log p N + 1)` exceeds `N`. The sum of
their reciprocals over the primes `p ≤ N` is at most `2 / √(N + 1)` and hence tends to `0` as
`N → ∞`; for every real `x`, the corresponding real-cutoff sum over `p ≤ ⌊x⌋₊` is at most
`2 / √x`, which controls the tails left out by the regrouping.

## Main results

* `Nat.filter_isPrimePow_Icc_eq_biUnion`: the prime powers in `Icc 1 N` equal the union over
  `p ∈ primesLE N` of the powers `p ^ k` for `k ∈ Icc 1 (Nat.log p N)`.
* `Nat.prod_filter_isPrimePow_Icc_eq_prod_primesLE_prod_Icc_log` and
  `Nat.sum_filter_isPrimePow_Icc_eq_sum_primesLE_sum_Icc_log`: regrouping of a finite product or
  sum over the prime powers in `Icc 1 N` by the prime base.
* `Nat.prod_Icc_eq_prod_primesLE_prod_Icc_log` and `Nat.sum_Icc_eq_sum_primesLE_sum_Icc_log`:
  regrouping for a function supported on the prime powers in `Icc 1 N`.
* `Nat.sum_primesLE_inv_pow_log_succ_le`:
  `∑ p ∈ primesLE N, ((p : ℝ) ^ (p.log N + 1))⁻¹ ≤ 2 / √(N + 1)` for every `N : ℕ`.
* `Nat.tendsto_sum_primesLE_inv_pow_log_succ`: `∑ p ≤ N, 1 / p ^ (Nat.log p N + 1)` tends to `0`.
* `TauCeti.sum_primesLE_inv_pow_log_succ_le`: `∑ p ≤ ⌊x⌋₊, 1 / p ^ (Nat.log p ⌊x⌋₊ + 1) ≤ 2 / √x`
  for every real `x`.

## References

The regrouping adapts the regrouping step of Mathlib's `Chebyshev.psi_eq_sum_mul_log_prime`, which
carries it out for the von Mangoldt function.
-/

public section

open Filter Finset
open scoped Topology

namespace Nat

section Regrouping

/-- The prime powers in `[1, N]` are the union, over primes `p ≤ N`, of the powers `p ^ k` with
`1 ≤ k ≤ Nat.log p N`. -/
theorem filter_isPrimePow_Icc_eq_biUnion (N : ℕ) :
    (Icc 1 N).filter IsPrimePow =
      (primesLE N).biUnion fun p ↦ (Icc 1 (p.log N)).image (p ^ ·) := by
  ext n
  simp only [mem_filter, mem_Icc, isPrimePow_nat_iff, mem_biUnion, mem_primesLE, mem_image]
  constructor
  · rintro ⟨⟨-, hnN⟩, p, k, hp, hk, rfl⟩
    exact ⟨p, ⟨(Nat.le_self_pow hk.ne' p).trans hnN, hp⟩,
      k, ⟨hk, le_log_of_pow_le hp.one_lt hnN⟩, rfl⟩
  · rintro ⟨p, ⟨-, hp⟩, k, ⟨hk, hkN⟩, rfl⟩
    exact ⟨⟨one_le_pow _ _ hp.pos, pow_le_of_le_log (by rintro rfl; simp at hkN; lia) hkN⟩,
      p, k, hp, hk, rfl⟩

/-- A finite product over the prime powers in `[1, N]`, regrouped by the prime base: the
prime powers `1 ≤ n ≤ N` are the powers `p ^ k` with `p ≤ N` prime and
`1 ≤ k ≤ Nat.log p N`. -/
@[to_additive sum_filter_isPrimePow_Icc_eq_sum_primesLE_sum_Icc_log
/-- A finite sum over the prime powers in `[1, N]`, regrouped by the prime base: the
prime powers `1 ≤ n ≤ N` are the powers `p ^ k` with `p ≤ N` prime and
`1 ≤ k ≤ Nat.log p N`. -/]
theorem prod_filter_isPrimePow_Icc_eq_prod_primesLE_prod_Icc_log {M : Type*} [CommMonoid M]
    (f : ℕ → M) (N : ℕ) :
    ∏ n ∈ Icc 1 N with IsPrimePow n, f n =
      ∏ p ∈ primesLE N, ∏ k ∈ Icc 1 (p.log N), f (p ^ k) := by
  rw [filter_isPrimePow_Icc_eq_biUnion, prod_biUnion]
  · exact prod_congr rfl fun p hp ↦
      prod_image fun _ _ _ _ h ↦ Nat.pow_right_injective (two_le_of_mem_primesLE hp) h
  · intro p hp q hq hpq
    simp only [Function.onFun, disjoint_left, mem_image, mem_Icc]
    rintro _ ⟨k, ⟨hk, -⟩, rfl⟩ ⟨l, ⟨hl, -⟩, h⟩
    exact hpq ((prime_of_mem_primesLE hq).pow_inj' (prime_of_mem_primesLE hp) (by lia) (by lia)
      h).1.symm

/-- A finite product of a function equal to `1` off the prime powers in `[1, N]`, regrouped by the
prime base: the terms `f n` with `1 ≤ n ≤ N` are the terms `f (p ^ k)` with `p ≤ N` prime and
`1 ≤ k ≤ Nat.log p N`. -/
@[to_additive
/-- A finite sum of a function vanishing off the prime powers in `[1, N]`, regrouped by the prime
base: the terms `f n` with `1 ≤ n ≤ N` are the terms `f (p ^ k)` with `p ≤ N` prime and
`1 ≤ k ≤ Nat.log p N`. -/]
theorem prod_Icc_eq_prod_primesLE_prod_Icc_log {M : Type*} [CommMonoid M] {f : ℕ → M} {N : ℕ}
    (hf : ∀ n ∈ Icc 1 N, ¬IsPrimePow n → f n = 1) :
    ∏ n ∈ Icc 1 N, f n = ∏ p ∈ primesLE N, ∏ k ∈ Icc 1 (p.log N), f (p ^ k) := by
  rw [← prod_filter_isPrimePow_Icc_eq_prod_primesLE_prod_Icc_log]
  exact (prod_filter_of_ne fun n hn hne ↦ by_contra fun h ↦ hne (hf n hn h)).symm

end Regrouping

section OmittedPrimePowerTail

/-- For every natural number `N`, the reciprocals of the first omitted prime powers
`p ^ (Nat.log p N + 1)` over the primes `p ≤ N` sum to at most `2 / √(N + 1)`. -/
theorem sum_primesLE_inv_pow_log_succ_le (N : ℕ) :
    ∑ p ∈ primesLE N, ((p : ℝ) ^ (p.log N + 1))⁻¹ ≤ 2 / Real.sqrt (N + 1) := by
  set y : ℝ := N + 1
  set m : ℕ := ⌊Real.sqrt y⌋₊
  have hy : 1 ≤ y := by simp [y]
  have hm1 : 1 ≤ m := (Nat.one_le_floor_iff _).mpr (Real.one_le_sqrt.mpr hy)
  have h1 : ∑ p ∈ primesLE N with p ≤ m, ((p : ℝ) ^ (p.log N + 1))⁻¹ ≤ ((m : ℝ) - 1) / y := by
    have hcard : (((primesLE N).filter (· ≤ m)).card : ℝ) ≤ (m : ℝ) - 1 := by
      have hsub : (primesLE N).filter (· ≤ m) ⊆ Icc 2 m := fun p hp ↦
        mem_Icc.mpr ⟨two_le_of_mem_primesLE (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
      simpa [Nat.card_Icc, Nat.cast_sub hm1] using (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
    calc ∑ p ∈ primesLE N with p ≤ m, ((p : ℝ) ^ (p.log N + 1))⁻¹
        ≤ ∑ _ ∈ (primesLE N).filter (· ≤ m), y⁻¹ := sum_le_sum fun p hp ↦ by
          have hlt := lt_pow_succ_log_self (one_lt_of_mem_primesLE (mem_filter.mp hp).1) N
          exact inv_anti₀ (by positivity)
            (by simpa [y] using (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hlt))
      _ = (((primesLE N).filter (· ≤ m)).card : ℝ) * y⁻¹ := by simp [nsmul_eq_mul]
      _ ≤ ((m : ℝ) - 1) / y := by rw [div_eq_mul_inv]; gcongr
  have h2 : ∑ p ∈ primesLE N with ¬p ≤ m, ((p : ℝ) ^ (p.log N + 1))⁻¹ ≤ (m : ℝ)⁻¹ := by
    calc ∑ p ∈ primesLE N with ¬p ≤ m, ((p : ℝ) ^ (p.log N + 1))⁻¹
        ≤ ∑ p ∈ primesLE N with ¬p ≤ m, ((p : ℝ) ^ 2)⁻¹ := sum_le_sum fun p hp ↦ by
          have hp1 := one_lt_of_mem_primesLE (mem_filter.mp hp).1
          have hlog : 1 ≤ p.log N := log_pos hp1 (le_of_mem_primesLE (mem_filter.mp hp).1)
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (mod_cast hp1.le) (by lia))
      _ ≤ ∑ i ∈ Ioc m N, ((i : ℝ) ^ 2)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg (fun p hp ↦ mem_Ioc.mpr
            ⟨not_le.mp (mem_filter.mp hp).2, le_of_mem_primesLE (mem_filter.mp hp).1⟩)
            fun _ _ _ ↦ by positivity
      _ ≤ (m : ℝ)⁻¹ := by
          rcases le_or_gt m N with h | h
          · exact (sum_Ioc_inv_sq_le_sub (by lia) h).trans (sub_le_self _ (by positivity))
          · simp [Ioc_eq_empty_of_le h.le]
  have hle : (m : ℝ) ≤ Real.sqrt y := Nat.floor_le (by positivity)
  have hlt : Real.sqrt y < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt (by positivity)
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hcomb : ((m : ℝ) - 1) / y + (m : ℝ)⁻¹ ≤ 2 / Real.sqrt y := by
    rw [inv_eq_one_div, div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : (Real.sqrt y - m) ^ 2 ≤ m := by nlinarith
    nlinarith [Real.sqrt_nonneg y]
  rw [← sum_filter_add_sum_filter_not (primesLE N) (· ≤ m)]
  linarith

/-- The reciprocals of the first omitted prime powers `p ^ (Nat.log p N + 1)`, summed over the
primes `p ≤ N`, tend to `0` as `N → ∞`. -/
theorem tendsto_sum_primesLE_inv_pow_log_succ :
    Tendsto (fun N : ℕ ↦ ∑ p ∈ primesLE N, ((p : ℝ) ^ (p.log N + 1))⁻¹) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ sum_nonneg fun _ _ ↦ by positivity) sum_primesLE_inv_pow_log_succ_le
    (tendsto_const_nhds.div_atTop <|
      Real.tendsto_sqrt_atTop.comp <|
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

end OmittedPrimePowerTail

end Nat

namespace TauCeti

/-- Real-cutoff form of `Nat.sum_primesLE_inv_pow_log_succ_le`: for every real `x`, the reciprocals
of the first omitted prime powers `p ^ (Nat.log p ⌊x⌋₊ + 1)` over the primes `p ≤ ⌊x⌋₊` sum to at
most `2 / √x`. -/
theorem sum_primesLE_inv_pow_log_succ_le (x : ℝ) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((p : ℝ) ^ (p.log ⌊x⌋₊ + 1))⁻¹ ≤ 2 / Real.sqrt x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [Nat.floor_of_nonpos hx, Nat.primesLE_zero, sum_empty]
    positivity
  · exact (Nat.sum_primesLE_inv_pow_log_succ_le ⌊x⌋₊).trans <|
      div_le_div_of_nonneg_left zero_le_two (Real.sqrt_pos_of_pos hx)
        (Real.sqrt_le_sqrt (Nat.lt_floor_add_one x).le)

end TauCeti
