/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arend Mellendijk, OpenAI Codex
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Count
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt

/-!
# Counting in natural intervals

The exact number of multiples of `d` in `(a, b]` is `b / d - a / d`.
This supplies the exact local counts for interval sieves. Complementing Mathlib's
`Nat.Ioc_filter_dvd_card_eq_div`, the non-multiples of `d` in `(0, n]` combine with `n / d` to
give `n`, and those in `[1, n)` combine with `(n - 1) / d` to give `n - 1`. A sum over the
multiples of `p` in `[1, K]` is the sum over `p * k` for `k ∈ [1, K / p]`.
The counting argument is adapted from [Arend Mellendijk, PNT+, BrunTitchmarsh.lean]
(https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/7c7892801a0937aa6925e531a5e2c105bd20690b/PrimeNumberTheoremAnd/BrunTitchmarsh.lean).

For a decidable predicate `p`, the number of `n` in a half-open interval `[l, u)` satisfying `p`
is the difference `Nat.count p u - Nat.count p l` of two initial counts
(`Nat.card_filter_Ico_eq_count_sub`); for a closed interval `[l, u]` it is
`Nat.count p (u + 1) - Nat.count p l` (`Nat.card_filter_Icc_eq_count_sub`). In particular there
are `⌊n/2⌋` odd numbers below `n` (`Nat.card_filter_odd_range`).

The squares in `[1, N]` are the `m²` for `m ∈ [1, ⌊√N⌋]`, so a sum over them is a sum over `m`
(`Nat.sum_Icc_filter_isSquare_eq`) and there are `Nat.sqrt N` of them
(`Nat.card_Icc_filter_isSquare`).

A window `[lo, a + b)` whose lower end `lo` is at least the truncated difference `a - b` has at
most `2 * b` elements. This covers both `[a - b, a + b)`, the `k` with `a ≤ k + b` and
`k < a + b`, and `[a + 1 - b, a + b)`, the `k` with `a < k + b` and `k < a + b`. Dyadic
decompositions sum over such windows of neighbouring scales.
-/

public section

namespace Nat

/-- The number of multiples in a half-open natural interval is a difference of quotients.
This includes a zero divisor and intervals whose endpoints are reversed. -/
theorem Ioc_filter_dvd_card (a b d : ℕ) :
    ((Finset.Ioc a b).filter (d ∣ ·)).card = b / d - a / d := by
  rcases le_total a b with h | h
  · have hcard := Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
      (s := Finset.Ioc 0 a) (t := Finset.Ioc a b) (p := (d ∣ ·)) (q := (d ∣ ·))
      (Finset.Ioc_disjoint_Ioc_of_le le_rfl))
    rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) h,
      Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at hcard
    omega
  · simp [Finset.Ioc_eq_empty_of_le h, Nat.div_le_div_right h]

/-- Among the naturals in `(0, n]`, those not divisible by `d` together with the `n / d`
multiples of `d` account for all `n` elements. -/
theorem Ioc_filter_not_dvd_card_add_div (n d : ℕ) :
    ((Finset.Ioc 0 n).filter (¬ d ∣ ·)).card + n / d = n := by
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Ioc 0 n) (fun x ↦ d ∣ x)
  rw [Ioc_filter_dvd_card_eq_div, Nat.card_Ioc, Nat.sub_zero, add_comm] at hpart
  exact hpart

/-- Among the naturals in `[1, n)`, those not divisible by `d` together with the `(n - 1) / d`
multiples of `d` account for all `n - 1` elements. -/
theorem Ico_filter_not_dvd_card_add_div (n d : ℕ) :
    ((Finset.Ico 1 n).filter (¬ d ∣ ·)).card + (n - 1) / d = n - 1 := by
  rcases n with _ | m
  · simp
  · have hIco : Finset.Ico 1 (m + 1) = Finset.Ioc 0 m := by
      simpa only [Nat.zero_add] using Finset.Ico_add_one_add_one_eq_Ioc 0 m
    rw [hIco, Nat.add_sub_cancel, Ioc_filter_not_dvd_card_add_div]

/-- A sum over the multiples of `p` in `[1, K]` is a sum over `p * k` for `k ∈ [1, K / p]`. Both
sides vanish for `p = 0`. -/
theorem sum_Icc_filter_dvd_eq {M : Type*} [AddCommMonoid M] (g : ℕ → M) (p K : ℕ) :
    ∑ n ∈ Finset.Icc 1 K with p ∣ n, g n = ∑ k ∈ Finset.Icc 1 (K / p), g (p * k) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [Nat.div_zero, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc, zero_dvd_iff] at hn
    omega
  have hp' : 0 < p := Nat.pos_of_ne_zero hp
  refine Eq.trans ?_ (Finset.sum_map (Finset.Icc 1 (K / p)) ⟨(p * ·), mul_right_injective₀ hp⟩ g)
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨h1, hK⟩, k, rfl⟩
    refine ⟨k, ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h1), ?_⟩, rfl⟩
    rwa [Nat.le_div_iff_mul_le hp', mul_comm]
  · rintro ⟨k, ⟨hk1, hkK⟩, rfl⟩
    rw [Nat.le_div_iff_mul_le hp', mul_comm] at hkK
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp (by omega)), hkK⟩, dvd_mul_right p k⟩

/-- A window `[lo, a + b)` whose lower end `lo` is at least the truncated difference `a - b` has
at most `2 * b` elements. The bound is attained by `[a - b, a + b)` when `b ≤ a`. -/
theorem card_Ico_add_le_two_mul_of_sub_le (a b : ℕ) {lo : ℕ} (h : a - b ≤ lo) :
    (Finset.Ico lo (a + b)).card ≤ 2 * b := by
  rw [card_Ico]
  omega

/-- The number of `n` in the half-open interval `[l, u)` satisfying `p` is
`Nat.count p u - Nat.count p l`, with natural-number subtraction. For `l ≥ u` the interval is
empty and both sides are zero.

This is the splitting of a filtered initial range at `l` with which Mathlib's
`Nat.primeCounting'_add_le` begins, stated for an arbitrary decidable predicate and as an
equality. -/
theorem card_filter_Ico_eq_count_sub (p : ℕ → Prop) [DecidablePred p] (l u : ℕ) :
    ((Finset.Ico l u).filter p).card = count p u - count p l := by
  rcases le_or_gt l u with h | h
  · have hsplit : count p l + ((Finset.Ico l u).filter p).card = count p u := by
      simpa only [count_eq_card_filter_range, Finset.card_filter] using
        Finset.sum_range_add_sum_Ico (fun n ↦ if p n then 1 else 0) h
    omega
  · have hle : count p u ≤ count p l := count_monotone p h.le
    simp only [Finset.Ico_eq_empty_of_le h.le, Finset.filter_empty, Finset.card_empty,
      Nat.sub_eq_zero_of_le hle]

/-- The number of `n` in `[l, u]` satisfying `p` is `Nat.count p (u + 1) - Nat.count p l`, with
natural-number subtraction. For `l > u` the interval is empty and both sides are zero. -/
theorem card_filter_Icc_eq_count_sub (p : ℕ → Prop) [DecidablePred p] (l u : ℕ) :
    ((Finset.Icc l u).filter p).card = count p (u + 1) - count p l := by
  rw [← Finset.Ico_add_one_right_eq_Icc, card_filter_Ico_eq_count_sub]

/-- There are `⌊n/2⌋` odd numbers below `n`. -/
theorem card_filter_odd_range (n : ℕ) : ((Finset.range n).filter Odd).card = n / 2 := by
  have h := count_modEq_card n two_pos 1
  simp only [count_eq_card_filter_range, show ¬ 1 % 2 < n % 2 by omega, ite_false, add_zero] at h
  rw [← h]
  exact congrArg Finset.card (Finset.filter_congr fun x _ ↦ odd_iff)

/-- A sum over the squares in `[1, N]` is a sum over `m ^ 2` for `m ∈ [1, ⌊√N⌋]`. -/
theorem sum_Icc_filter_isSquare_eq {M : Type*} [AddCommMonoid M] (g : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N with IsSquare n, g n = ∑ m ∈ Finset.Icc 1 (Nat.sqrt N), g (m ^ 2) := by
  have hsq {n : ℕ} (hn : IsSquare n) : Nat.sqrt n ^ 2 = n := by
    obtain ⟨r, rfl⟩ := hn
    rw [Nat.sqrt_eq, sq]
  refine Finset.sum_nbij' Nat.sqrt (· ^ 2) (fun n hn ↦ ?_) (fun m hm ↦ ?_)
    (fun n hn ↦ hsq (Finset.mem_filter.mp hn).2) (fun m _ ↦ Nat.sqrt_eq' m)
    (fun n hn ↦ by rw [hsq (Finset.mem_filter.mp hn).2])
  all_goals simp only [Finset.mem_filter, Finset.mem_Icc] at *
  · obtain ⟨⟨h1, h2⟩, r, rfl⟩ := hn
    rw [Nat.sqrt_eq]
    exact ⟨by nlinarith, Nat.le_sqrt.mpr h2⟩
  · exact ⟨⟨Nat.one_le_pow _ _ hm.1, Nat.le_sqrt'.mp hm.2⟩, m, sq m⟩

/-- There are `⌊√N⌋` squares in `[1, N]`. -/
theorem card_Icc_filter_isSquare (N : ℕ) :
    ((Finset.Icc 1 N).filter IsSquare).card = Nat.sqrt N := by
  rw [Finset.card_eq_sum_ones, sum_Icc_filter_isSquare_eq (fun _ ↦ 1), ← Finset.card_eq_sum_ones,
    Nat.card_Icc, add_tsub_cancel_right]

end Nat
