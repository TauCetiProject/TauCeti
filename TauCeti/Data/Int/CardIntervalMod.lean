/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Finset.Max
import TauCeti.Algebra.Order.Floor.Abs

/-!
# Bounds for the integers of an interval with given residue

Mathlib's `Int.Ico_filter_modEq_card` counts the integers of `[a, b)` congruent to `v` modulo
`r > 0` exactly, as a difference of two ceilings. For estimates, the useful consequence is the
uniform bound `(b - a) / r + 1`, independent of the residue `v`: a box of side `L` in `ℤ^n`
contains at most `(L / r + 1) ^ n` points of any one residue class modulo `r`.

For `q > 0`, the integers `x` of `[a, b)` with `q ∣ t - k x`, for any `t` and `k`, are congruent
to each other modulo `q / gcd(q, k)`, so there are at most `gcd(q, k) #(Ico a b) / q + 1` of
them, where `#(Ico a b)` is `b - a` when `a ≤ b` and `0` otherwise, so that the interval may be
empty (`Int.card_Ico_filter_dvd_sub_mul_le`). Similarly, a closed interval `[a, b]` contains at
most `(b - a).toNat / q + 1` multiples of `q : ℕ` (`Int.card_Icc_filter_dvd_le`).

For the integers of `(a, b]`, `Int.abs_card_Ioc_filter_modEq_sub_div_lt` is the two-sided form:
the count differs from `(b - a) / r` by less than one.
`Nat.abs_card_Ioc_filter_modEq_sub_div_lt` is the same statement for natural endpoints, modulus
and residue. This is the remainder bound for a sieve
on an arithmetic progression.

For a real interval `(x, x + y]` of length `y ≥ 0`, any two natural numbers of it in one residue
class modulo `r > 0` differ by a multiple of `r` less than `y`, so there are fewer than
`y / r + 1` of them (`Nat.card_Ioc_floor_filter_modEq_lt`). For `x ≥ 0`, the natural numbers of
`(0, x]` in one residue class modulo `r > 0` number `x / r` up to an error of absolute value less
than one (`Nat.abs_card_Ioc_floor_filter_modEq_sub_div_lt`).

Modulo `0` a residue class has at most one member (`Nat.card_filter_modEq_zero_le_one`). For
coprime `d` and `k`, the multiples of `d` congruent to `a` modulo `k` form one residue class
modulo `d k`, by the Chinese remainder theorem (`Nat.filter_dvd_and_modEq_eq_filter_modEq_mul`).

## Provenance

`Int.card_Icc_filter_dvd_le` is adapted from `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC), `grh/src/New/Congruences/Lifting/SidePoints.lean`
(`New.Lift.card_filter_dvd_Icc_le`), generalized to arbitrary integer intervals `Finset.Icc a b`.
-/

public section

open Finset

namespace Int

/-- An interval `[a, b)` of integers with `a ≤ b` contains at most `(b - a) / r + 1` integers
congruent to `v` modulo `r > 0`, whatever the residue `v`. -/
theorem card_Ico_filter_modEq_le {r : ℤ} (hr : 0 < r) {a b : ℤ} (hab : a ≤ b) (v : ℤ) :
    (#{x ∈ Ico a b | x ≡ v [ZMOD r]} : ℚ) ≤ (b - a) / r + 1 := by
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have hcard : ((#{x ∈ Ico a b | x ≡ v [ZMOD r]} : ℤ) : ℚ) =
      ((max (⌈(b - v) / (r : ℚ)⌉ - ⌈(a - v) / (r : ℚ)⌉) 0 : ℤ) : ℚ) := by
    rw [Ico_filter_modEq_card _ _ hr]
  rw [Int.cast_natCast] at hcard
  rw [hcard, Int.cast_max, Int.cast_zero, max_le_iff]
  have hba : (0 : ℚ) ≤ (b - a) / r := div_nonneg (by exact_mod_cast sub_nonneg.mpr hab) hr'.le
  refine ⟨?_, by linarith⟩
  have h₁ := Int.ceil_lt_add_one ((b - v) / (r : ℚ))
  have h₂ := Int.le_ceil ((a - v) / (r : ℚ))
  have hsplit : ((b : ℚ) - a) / r = (b - v) / r - (a - v) / r := by ring
  push_cast
  linarith

/-- For `q > 0`, an interval `[a, b)` of integers, possibly empty, contains at most
`gcd(q, k) #(Ico a b) / q + 1` integers `x` with `q ∣ t - k x`, for any `t` and `k`: any two of
them are congruent modulo `q / gcd(q, k)`. -/
theorem card_Ico_filter_dvd_sub_mul_le (t k : ℤ) {q : ℤ} (hq : 0 < q) (a b : ℤ) :
    (#{x ∈ Ico a b | q ∣ t - k * x} : ℚ) ≤ Int.gcd q k * #(Ico a b) / q + 1 := by
  rcases lt_or_ge b a with hba | hab
  · rw [Ico_eq_empty_of_le hba.le, filter_empty, card_empty, Nat.cast_zero]
    positivity
  have hlen : (#(Ico a b) : ℚ) = b - a := by exact_mod_cast card_Ico_of_le a b hab
  rw [hlen]
  by_cases h : ∃ x₀, q ∣ t - k * x₀
  · obtain ⟨x₀, hx₀⟩ := h
    have hg : (Int.gcd q k : ℤ) ∣ q := Int.gcd_dvd_left ..
    have hg0 : (Int.gcd q k : ℤ) ≠ 0 := by
      exact_mod_cast (Int.gcd_pos_of_ne_zero_left k hq.ne').ne'
    have hr : 0 < q / Int.gcd q k := Int.ediv_pos_of_pos_of_dvd hq (by positivity) hg
    have hsub : {x ∈ Ico a b | q ∣ t - k * x} ⊆ {x ∈ Ico a b | x ≡ x₀ [ZMOD q / Int.gcd q k]} :=
      monotone_filter_right _ fun x _ hx ↦ Int.ModEq.cancel_left_div_gcd hq <|
        Int.modEq_iff_dvd.mpr (by simpa [mul_sub] using dvd_sub hx hx₀)
    calc (#{x ∈ Ico a b | q ∣ t - k * x} : ℚ)
        ≤ #{x ∈ Ico a b | x ≡ x₀ [ZMOD q / Int.gcd q k]} := by exact_mod_cast card_le_card hsub
      _ ≤ (b - a) / ((q / Int.gcd q k : ℤ) : ℚ) + 1 := card_Ico_filter_modEq_le hr hab x₀
      _ = Int.gcd q k * (b - a) / q + 1 := by
        rw [Int.cast_div hg (by exact_mod_cast hg0), Int.cast_natCast, div_div_eq_mul_div,
          mul_comm]
  · push Not at h
    have hba : (0 : ℚ) ≤ b - a := by exact_mod_cast sub_nonneg.mpr hab
    rw [filter_false_of_mem fun x _ ↦ h x, card_empty, Nat.cast_zero]
    positivity

/-- An interval `[a, b]` of integers, possibly empty, contains at most `(b - a).toNat / q + 1`
multiples of `q : ℕ`. For `q = 0` the only multiple is `0`. -/
theorem card_Icc_filter_dvd_le (a b : ℤ) (q : ℕ) :
    #{k ∈ Finset.Icc a b | (q : ℤ) ∣ k} ≤ (b - a).toNat / q + 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · suffices #{k ∈ Finset.Icc a b | (0 : ℤ) ∣ k} ≤ 1 by simpa using this
    exact Finset.card_le_one.2 fun x hx y hy ↦ by
      have hx0 : x = 0 := zero_dvd_iff.1 (Finset.mem_filter.1 hx).2
      have hy0 : y = 0 := zero_dvd_iff.1 (Finset.mem_filter.1 hy).2
      rw [hx0, hy0]
  by_cases hab : a ≤ b
  · have hq_pos : (0 : ℤ) < q := Int.natCast_pos.2 hq
    have h_card : #(Finset.Icc (0 : ℤ) ((b - a).toNat / q : ℕ)) = (b - a).toNat / q + 1 := by
      rw [Int.card_Icc, sub_zero]
      norm_cast
    rw [← h_card]
    refine Finset.card_le_card_of_injOn (fun k ↦ (k - a) / q) ?_ ?_
    · intro k hk
      obtain ⟨h_lower, h_upper⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1
      refine Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨Int.ediv_nonneg (by omega) hq_pos.le, ?_⟩)
      exact_mod_cast Int.ediv_le_ediv hq_pos (by omega : k - a ≤ (b - a).toNat)
    · intro k hk l hl h_eq
      obtain ⟨-, x, rfl⟩ := Finset.mem_filter.1 hk
      obtain ⟨-, y, rfl⟩ := Finset.mem_filter.1 hl
      simp only [sub_eq_neg_add _ a, Int.add_mul_ediv_left _ _ hq_pos.ne', add_right_inj] at h_eq
      rw [h_eq]
  · simp [Finset.Icc_eq_empty hab]

/-- An interval `(a, b]` of integers with `a ≤ b` contains `(b - a) / r` integers congruent to `v`
modulo `r > 0`, up to an error of absolute value less than one, whatever the residue `v`. -/
theorem abs_card_Ioc_filter_modEq_sub_div_lt {r : ℤ} (hr : 0 < r) {a b : ℤ} (hab : a ≤ b)
    (v : ℤ) : |(#{x ∈ Ioc a b | x ≡ v [ZMOD r]} : ℚ) - ((b : ℚ) - a) / r| < 1 := by
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have hcard : ((#{x ∈ Ioc a b | x ≡ v [ZMOD r]} : ℤ) : ℚ) =
      ((max (⌊((b : ℚ) - v) / r⌋ - ⌊((a : ℚ) - v) / r⌋) 0 : ℤ) : ℚ) := by
    rw [Ioc_filter_modEq_card _ _ hr]
  have hmono : ⌊((a : ℚ) - v) / r⌋ ≤ ⌊((b : ℚ) - v) / r⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right
      (sub_le_sub_right (by exact_mod_cast hab) _) hr'.le)
  have hsplit : ((b : ℚ) - a) / r = ((b : ℚ) - v) / r - ((a : ℚ) - v) / r := by ring
  rw [Int.cast_natCast] at hcard
  rw [hcard, max_eq_left (sub_nonneg.2 hmono), hsplit]
  exact Int.abs_floor_sub_floor_sub_lt _ _

end Int

namespace Nat

/-- An interval `(a, b]` of naturals with `a ≤ b` contains `(b - a) / r` integers congruent to `v`
modulo `r > 0`, up to an error of absolute value less than one, whatever the residue `v`. -/
theorem abs_card_Ioc_filter_modEq_sub_div_lt {r : ℕ} (hr : 0 < r) {a b : ℕ} (hab : a ≤ b)
    (v : ℕ) : |(#{x ∈ Ioc a b | x ≡ v [MOD r]} : ℚ) - ((b : ℚ) - a) / r| < 1 := by
  have h := Int.abs_card_Ioc_filter_modEq_sub_div_lt (r := r) (by exact_mod_cast hr)
    (a := a) (b := b) (by exact_mod_cast hab) v
  rw [← Nat.Ioc_filter_modEq_cast a b, card_map] at h
  simpa only [Int.cast_natCast] using h

/-- For `y ≥ 0` and `r > 0`, the natural numbers of `(⌊x⌋₊, ⌊x + y⌋₊]` in one residue class
modulo `r` number fewer than `y / r + 1`: any two of them differ by a multiple of `r` less
than `y`. -/
theorem card_Ioc_floor_filter_modEq_lt {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorSemiring K] (x : K) {y : K} (hy : 0 ≤ y) {r : ℕ} (hr : 0 < r)
    (v : ℕ) : (#{n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | n ≡ v [MOD r]} : K) < y / r + 1 := by
  rcases ({n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | n ≡ v [MOD r]}).eq_empty_or_nonempty with hS | hS
  · rw [hS, card_empty, Nat.cast_zero]
    positivity
  -- All members lie in the class of the least member `m`, in `[m, ⌊x + y⌋₊]`.
  set m := Finset.min' _ hS
  obtain ⟨hmI, hmv⟩ := mem_filter.mp (Finset.min'_mem _ hS)
  obtain ⟨hm₁, hm₂⟩ := mem_Ioc.mp hmI
  have hsub : {n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | n ≡ v [MOD r]} ⊆
      insert m {n ∈ Ioc m ⌊x + y⌋₊ | n ≡ m [MOD r]} := by
    intro n hn
    obtain ⟨hnI, hnv⟩ := mem_filter.mp hn
    rcases (Finset.min'_le _ n hn).eq_or_lt with h | h
    · rw [← h]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem
        (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h, (mem_Ioc.mp hnI).2⟩, hnv.trans hmv.symm⟩)
  -- The members above `m` number `⌊(⌊x + y⌋₊ - m) / r⌋`.
  have hcount : (#{n ∈ Ioc m ⌊x + y⌋₊ | n ≡ m [MOD r]} : ℚ) ≤ ((⌊x + y⌋₊ : ℚ) - m) / r := by
    have h := Nat.Ioc_filter_modEq_card m ⌊x + y⌋₊ hr m
    rw [sub_self, zero_div, Int.floor_zero, sub_zero] at h
    have hz : (0 : ℚ) ≤ ((⌊x + y⌋₊ : ℚ) - m) / r :=
      div_nonneg (sub_nonneg.2 (by exact_mod_cast hm₂)) (by positivity)
    have h' : ((#{n ∈ Ioc m ⌊x + y⌋₊ | n ≡ m [MOD r]} : ℤ) : ℚ) ≤ ((⌊x + y⌋₊ : ℚ) - m) / r := by
      rw [h, Int.cast_max, Int.cast_zero]
      exact max_le (Int.floor_le _) hz
    exact_mod_cast h'
  have hcountK := (Rat.cast_le (K := K)).mpr hcount
  push_cast at hcountK
  -- `⌊x + y⌋₊ ≤ x + y` and `m > x`, so `⌊x + y⌋₊ - m < y`.
  have hxy : 0 ≤ x + y := by
    have h := Nat.floor_pos.mp (by omega : 0 < ⌊x + y⌋₊)
    linarith
  have hlen : (⌊x + y⌋₊ : K) - m < y := by
    have h₁ := Nat.floor_le hxy
    have h₂ : x < m := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hm₁)
    linarith
  have hS' := card_le_card hsub
  have hins := card_insert_le m {n ∈ Ioc m ⌊x + y⌋₊ | n ≡ m [MOD r]}
  have hcard : (#{n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | n ≡ v [MOD r]} : K) ≤
      #{n ∈ Ioc m ⌊x + y⌋₊ | n ≡ m [MOD r]} + 1 := by
    exact_mod_cast hS'.trans hins
  calc _ ≤ ((⌊x + y⌋₊ : K) - m) / r + 1 := by linarith
    _ < y / r + 1 := by gcongr

/-- For real `x ≥ 0` and `r > 0`, the natural numbers `n` with `0 < n ≤ x` in one residue class
modulo `r` number `x / r`, up to an error of absolute value less than one. -/
theorem abs_card_Ioc_floor_filter_modEq_sub_div_lt {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorSemiring K] {x : K} (hx : 0 ≤ x) {r : ℕ} (hr : 0 < r)
    (v : ℕ) : |(#{n ∈ Ioc 0 ⌊x⌋₊ | n ≡ v [MOD r]} : K) - x / r| < 1 := by
  set c := #{n ∈ Ioc 0 ⌊x⌋₊ | n ≡ v [MOD r]}
  have hrK : (0 : K) < r := by exact_mod_cast hr
  rw [abs_sub_lt_iff]
  constructor
  · have h := card_Ioc_floor_filter_modEq_lt (0 : K) hx hr v
    rw [Nat.floor_zero, zero_add] at h
    linarith
  · -- The exact count gives `⌊x⌋₊ < r (c + 1)`, hence `⌊x⌋₊ + 1 ≤ r (c + 1)`, which exceeds `x`.
    have hrQ : (0 : ℚ) < r := by exact_mod_cast hr
    have h := (abs_sub_lt_iff.mp (abs_card_Ioc_filter_modEq_sub_div_lt hr (zero_le ⌊x⌋₊) v)).2
    rw [Nat.cast_zero, sub_zero, sub_lt_iff_lt_add, div_lt_iff₀ hrQ] at h
    have hN : ⌊x⌋₊ < r * (c + 1) := by
      have h' : (⌊x⌋₊ : ℚ) < r * (c + 1) := by linarith
      exact_mod_cast h'
    have hxc : x < r * (c + 1) := by
      have h' : ((⌊x⌋₊ + 1 : ℕ) : K) ≤ r * (c + 1) := by exact_mod_cast hN
      push_cast at h'
      linarith [Nat.lt_floor_add_one x]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hrK]
    linarith

/-- Modulo `0` a residue class has at most one member: `n ≡ a [MOD 0]` means `n = a`. -/
theorem card_filter_modEq_zero_le_one (s : Finset ℕ) (a : ℕ) : #{n ∈ s | n ≡ a [MOD 0]} ≤ 1 :=
  card_le_one.2 fun m hm n hn ↦ by
    simp only [mem_filter, Nat.modEq_zero_iff] at hm hn
    rw [hm.2, hn.2]

/-- **The Chinese remainder theorem for a filter.** For coprime `d` and `k`, the `n` with `d ∣ n`
and `n ≡ a [MOD k]` are those congruent modulo `d * k` to the solution `chineseRemainder h 0 a`
of the two congruences. -/
theorem filter_dvd_and_modEq_eq_filter_modEq_mul {d k : ℕ} (h : d.Coprime k) (s : Finset ℕ)
    (a : ℕ) : {n ∈ s | d ∣ n ∧ n ≡ a [MOD k]} =
      {n ∈ s | n ≡ (chineseRemainder h 0 a : ℕ) [MOD d * k]} := by
  refine filter_congr fun n _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hn ↦ ⟨?_, ?_⟩⟩
  · exact chineseRemainder_modEq_unique h (modEq_zero_iff_dvd.2 h1) h2
  · exact modEq_zero_iff_dvd.1 ((ModEq.of_mul_right k hn).trans (chineseRemainder h 0 a).prop.1)
  · exact (ModEq.of_mul_left d hn).trans (chineseRemainder h 0 a).prop.2

end Nat
