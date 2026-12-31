/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arend Mellendijk, OpenAI Codex
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Data.Nat.Count
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt

/-!
# Counting in natural intervals

The exact number of multiples of `d` in `(a, b]` is `b / d - a / d` (`Nat.Ioc_filter_dvd_card`),
and for `[a, b)` it is `b / d + 1` on `[0, b + 1)` (`Nat.Ico_zero_add_one_filter_dvd_card`) and
`(b - 1) / d - a / d` on `[a + 1, b)` (`Nat.Ico_add_one_left_filter_dvd_card`). The quotient
difference `b / d - a / d` lies between `(b - a) / d` and `(b - a) / d + 1`
(`Nat.sub_div_le_div_sub_div`, `Nat.div_sub_div_le_sub_div_add_one`), and the same bounds hold for
multiples of `d` in `[a, b)` (`Nat.sub_div_le_Ico_filter_dvd_card`,
`Nat.Ico_filter_dvd_card_le_sub_div_add_one`).
This supplies the exact local counts for interval sieves. Complementing Mathlib's
`Nat.Ioc_filter_dvd_card_eq_div`, the non-multiples of `d` in `(0, n]` combine with `n / d` to
give `n`, those in `[1, n)` combine with `(n - 1) / d` to give `n - 1`, and those in `[0, n]`
combine with `n / d` to give `n`, so in an ordered field there are at least `(1 - 1 / d) n` of
the latter (`Nat.one_sub_one_div_mul_le_card_range_add_one_filter_not_dvd`). The multiples of `p`
in `[1, K]` are the `p * k` for `k ∈ [1, K / p]` (`Nat.Icc_filter_dvd_eq_image`), so a sum over
them is the sum over `p * k` (`Nat.sum_Icc_filter_dvd_eq`).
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

/-- The number of multiples of `d` in `[0, b + 1)` is `b / d + 1`, counting `0` itself. This
includes `d = 0`. -/
theorem Ico_zero_add_one_filter_dvd_card (b d : ℕ) :
    ((Finset.Ico 0 (b + 1)).filter (d ∣ ·)).card = b / d + 1 := by
  have hIco : Finset.Ico 0 (b + 1) = insert 0 (Finset.Ioc 0 b) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hIco, Finset.filter_insert]
  simp only [dvd_zero, ↓reduceIte]
  rw [Finset.card_insert_of_notMem (by simp), Ioc_filter_dvd_card_eq_div]

/-- The number of multiples of `d` in `[a + 1, b)` is `(b - 1) / d - a / d`. This includes a zero
divisor and intervals whose endpoints are reversed. -/
theorem Ico_add_one_left_filter_dvd_card (a b d : ℕ) :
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
    · rw [Ico_zero_add_one_filter_dvd_card, Nat.sub_zero]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · exact Nat.div_le_of_le_mul (Nat.lt_mul_div_succ b hd)
  · rw [Ico_add_one_left_filter_dvd_card]
    simpa only [Nat.sub_sub, Nat.add_comm 1 a] using sub_div_le_div_sub_div (b - 1) a d

/-- The number of multiples of `d` in `[a, b)` is at most `(b - a) / d + 1`. -/
theorem Ico_filter_dvd_card_le_sub_div_add_one (a b d : ℕ) :
    ((Finset.Ico a b).filter (d ∣ ·)).card ≤ (b - a) / d + 1 := by
  rcases a with _ | a
  · rcases b with _ | b
    · simp
    · rw [Ico_zero_add_one_filter_dvd_card, Nat.sub_zero]
      exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.le_succ b)) 1
  · rw [Ico_add_one_left_filter_dvd_card]
    simpa only [Nat.sub_sub, Nat.add_comm 1 a] using div_sub_div_le_sub_div_add_one (b - 1) a d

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

/-- Among the naturals in `[0, n]`, those not divisible by `d` together with the `n / d` nonzero
multiples of `d` account for all `n` nonzero elements, since `0` is a multiple of `d`. -/
theorem range_add_one_filter_not_dvd_card_add_div (n d : ℕ) :
    ((Finset.range (n + 1)).filter (¬ d ∣ ·)).card + n / d = n := by
  have h : (Finset.range (n + 1)).filter (¬ d ∣ ·) = (Finset.Ioc 0 n).filter (¬ d ∣ ·) := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      omega
  rw [h, Ioc_filter_not_dvd_card_add_div]

/-- At least `(1 - 1 / d) n` of the naturals in `[0, n]` are not divisible by `d`. -/
theorem one_sub_one_div_mul_le_card_range_add_one_filter_not_dvd {α : Type*} [Field α]
    [LinearOrder α] [IsStrictOrderedRing α] (n d : ℕ) :
    (1 - 1 / (d : α)) * n ≤ ((Finset.range (n + 1)).filter (¬ d ∣ ·)).card := by
  have hcard : (((Finset.range (n + 1)).filter (¬ d ∣ ·)).card : α) + ((n / d : ℕ) : α) = n := by
    exact_mod_cast range_add_one_filter_not_dvd_card_add_div n d
  have hle : ((n / d : ℕ) : α) ≤ n / d := cast_div_le
  have h : (1 - 1 / (d : α)) * n = n - n / d := by ring
  linarith

/-- The multiples of `p` in `[1, K]` are the `p * k` for `k ∈ [1, K / p]`. Both sides are empty
for `p = 0`. -/
theorem Icc_filter_dvd_eq_image (p K : ℕ) :
    {n ∈ Finset.Icc 1 K | p ∣ n} = (Finset.Icc 1 (K / p)).image (p * ·) := by
  ext n
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [Finset.mem_filter, Finset.mem_Icc, zero_dvd_iff, Nat.div_zero, Finset.mem_image]
    omega
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, hK⟩, k, rfl⟩
    refine ⟨k, ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h1), ?_⟩, rfl⟩
    rwa [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hp), mul_comm]
  · rintro ⟨k, ⟨hk1, hkK⟩, rfl⟩
    rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hp), mul_comm] at hkK
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp (by omega)), hkK⟩, dvd_mul_right p k⟩

/-- A sum over the multiples of `p` in `[1, K]` is a sum over `p * k` for `k ∈ [1, K / p]`. Both
sides vanish for `p = 0`. -/
theorem sum_Icc_filter_dvd_eq {M : Type*} [AddCommMonoid M] (g : ℕ → M) (p K : ℕ) :
    ∑ n ∈ Finset.Icc 1 K with p ∣ n, g n = ∑ k ∈ Finset.Icc 1 (K / p), g (p * k) := by
  rw [Icc_filter_dvd_eq_image]
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  exact Finset.sum_image fun _ _ _ _ h ↦ mul_left_cancel₀ hp h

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

/-- If every internal index in one unit interval is consecutive to every internal
index in another, the intervals must lie at opposite ends of $[0,3]$. -/
theorem eq_three_of_consecutive_internal_pairs {n i j : ℕ}
    (hl : 3 ≤ n) (hi : i < n) (hj : j < n)
    (hc : ∀ k, i ≤ k → k ≤ i + 1 → 0 < k → k < n →
      ∀ l, j ≤ l → l ≤ j + 1 → 0 < l → l < n → k + 1 = l ∨ l + 1 = k) :
    n = 3 ∧ (i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0) := by
  have single {a b : ℕ} (ha : a < n) (hb : b < n)
      (h : ∀ k, a ≤ k → k ≤ a + 1 → 0 < k → k < n →
        ∀ l, b ≤ l → l ≤ b + 1 → 0 < l → l < n → k + 1 = l ∨ l + 1 = k) :
      a = 0 ∨ a + 1 = n := by
    by_contra! hn
    have h₁ := h a le_rfl (by omega) (by omega) ha
    have h₂ := h (a + 1) (by omega) le_rfl (by omega) (by omega)
    specialize h₁ (max b 1) (by omega) (by omega) (by omega) (by omega)
    specialize h₂ (max b 1) (by omega) (by omega) (by omega) (by omega)
    omega
  have := single hi hj hc
  have := single hj hi fun l l₁ l₂ l₃ l₄ k k₁ k₂ k₃ k₄ ↦
    (hc k k₁ k₂ k₃ k₄ l l₁ l₂ l₃ l₄).symm
  specialize hc (max i 1) (by omega) (by omega) (by omega) (by omega)
    (max j 1) (by omega) (by omega) (by omega) (by omega)
  omega

end Nat
