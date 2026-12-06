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

/-!
# Counting in natural intervals

The exact number of multiples of `d` in `(a, b]` is `b / d - a / d`, which lies between
`(b - a) / d` and `(b - a) / d + 1` (`Nat.sub_div_le_div_sub_div`,
`Nat.div_sub_div_le_sub_div_add_one`), and the same bounds hold for multiples of `d` in `[a, b)`
(`Nat.sub_div_le_Ico_filter_dvd_card`, `Nat.Ico_filter_dvd_card_le_sub_div_add_one`). When
`n < (n / L) ^ 2`, `L < n / L` (`Nat.lt_div_of_lt_div_sq`) and `n < (L + 1) * (n / L)`
(`Nat.lt_add_one_mul_div_of_lt_div`).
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

/-- Truncated quotient subtraction is at least the quotient of the difference:
`(a - b) / d ≤ a / d - b / d`. -/
theorem sub_div_le_div_sub_div (a b d : ℕ) : (a - b) / d ≤ a / d - b / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  rcases le_or_gt b a with hab | hab
  · have hmul : (b / d + (a - b) / d) * d ≤ a := by
      rw [Nat.add_mul, Nat.mul_comm _ d, Nat.mul_comm _ d]
      exact (Nat.add_le_add (Nat.mul_div_le b d) (Nat.mul_div_le (a - b) d)).trans_eq
        (Nat.add_sub_of_le hab)
    have hle : b / d + (a - b) / d ≤ a / d := (Nat.le_div_iff_mul_le hd).2 hmul
    omega
  · simp [Nat.sub_eq_zero_of_le hab.le]

/-- Truncated quotient subtraction exceeds the quotient of the difference by at most `1`:
`a / d - b / d ≤ (a - b) / d + 1`. -/
theorem div_sub_div_le_sub_div_add_one (a b d : ℕ) : a / d - b / d ≤ (a - b) / d + 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  rcases le_or_gt b a with hab | hab
  · have hlt : a < (b / d + (a - b) / d + 2) * d := by
      calc
        a = b + (a - b) := (Nat.add_sub_of_le hab).symm
        _ < d * (b / d + 1) + d * ((a - b) / d + 1) :=
            Nat.add_lt_add (Nat.lt_mul_div_succ b hd) (Nat.lt_mul_div_succ (a - b) hd)
        _ = (b / d + (a - b) / d + 2) * d := by
            rw [← Nat.mul_add, Nat.mul_comm]
            congr 1; omega
    have hle : a / d < b / d + (a - b) / d + 2 := (Nat.div_lt_iff_lt_mul hd).2 hlt
    exact Nat.sub_le_iff_le_add'.2 ((Nat.lt_succ_iff.1 hle).trans_eq (add_assoc _ _ _))
  · simp [Nat.sub_eq_zero_of_le (Nat.div_le_div_right hab.le)]

private lemma Ico_zero_succ_filter_dvd_card (b d : ℕ) :
    ((Finset.Ico 0 (b + 1)).filter (d ∣ ·)).card = b / d + 1 := by
  have hIco : Finset.Ico 0 (b + 1) = insert 0 (Finset.Ioc 0 b) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hIco, Finset.filter_insert]
  simp only [dvd_zero, ↓reduceIte]
  rw [Finset.card_insert_of_notMem (by simp), Ioc_filter_dvd_card_eq_div]

private lemma Ico_succ_filter_dvd_card (a b d : ℕ) :
    ((Finset.Ico (a + 1) b).filter (d ∣ ·)).card = (b - 1) / d - a / d := by
  have hIco : Finset.Ico (a + 1) b = Finset.Ioc a (b - 1) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
  rw [hIco, Ioc_filter_dvd_card]

/-- The number of multiples of `d` in `[a, b)` is at least `(b - a) / d`. -/
theorem sub_div_le_Ico_filter_dvd_card (a b d : ℕ) :
    (b - a) / d ≤ ((Finset.Ico a b).filter (d ∣ ·)).card := by
  rcases a with _ | a
  · rcases b with _ | b
    · simp
    · rw [Ico_zero_succ_filter_dvd_card, Nat.sub_zero]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · exact Nat.div_le_of_le_mul (Nat.lt_mul_div_succ b hd)
  · rw [Ico_succ_filter_dvd_card]
    simpa only [Nat.sub_sub, Nat.add_comm 1 a] using sub_div_le_div_sub_div (b - 1) a d

/-- The number of multiples of `d` in `[a, b)` is at most `(b - a) / d + 1`. -/
theorem Ico_filter_dvd_card_le_sub_div_add_one (a b d : ℕ) :
    ((Finset.Ico a b).filter (d ∣ ·)).card ≤ (b - a) / d + 1 := by
  rcases a with _ | a
  · rcases b with _ | b
    · simp
    · rw [Ico_zero_succ_filter_dvd_card, Nat.sub_zero]
      exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.le_succ b)) 1
  · rw [Ico_succ_filter_dvd_card]
    simpa only [Nat.sub_sub, Nat.add_comm 1 a] using div_sub_div_le_sub_div_add_one (b - 1) a d

/-- If `n < (n / L) ^ 2`, then `L < n / L`. -/
theorem lt_div_of_lt_div_sq {n L : ℕ} (h : n < (n / L) ^ 2) : L < n / L := by
  have hq : 0 < n / L := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h
  exact (Nat.mul_lt_mul_right hq).1 ((Nat.mul_div_le n L).trans_lt (by simpa [pow_two] using h))

/-- If `L < n / L`, then `n < (L + 1) * (n / L)`. -/
theorem lt_add_one_mul_div_of_lt_div {n L : ℕ} (h : L < n / L) : n < (L + 1) * (n / L) := by
  have hL : 0 < L := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h
  calc
    n = L * (n / L) + n % L := (Nat.div_add_mod n L).symm
    _ < L * (n / L) + L := Nat.add_lt_add_left (Nat.mod_lt n hL) _
    _ < L * (n / L) + n / L := Nat.add_lt_add_left h _
    _ = (L + 1) * (n / L) := by rw [Nat.succ_mul]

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

end Nat
