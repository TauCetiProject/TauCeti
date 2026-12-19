/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Totient
public import TauCeti.Data.Rat.Mediant
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Data.Rat.NumDenDvd

/-!
# Farey sequences

The *Farey sequence* `F_n` is the set of rational numbers `x` with `0 ≤ x ≤ 1` whose denominator
in lowest terms is at most `n`, listed in increasing order. It is defined here as a finite set of
rational numbers, `Nat.fareySeq n : Finset ℚ`; the order is the order of `ℚ`, and equal fractions
such as `2 / 4` and `1 / 2` are one element. Both endpoints `0` and `1` belong to `F_n` for
`n ≥ 1`, and `F_0 = ∅`.

The elements of `F_n` with denominator exactly `k ≥ 2` are the `φ(k)` fractions `h / k` with
`0 < h < k` prime to `k`, and those with denominator `1` are `0` and `1`. Hence
`#F_n = 1 + ∑_{k = 1}^n φ(k)` for `n ≥ 1`.

Two terms `a / b < c / d` of `F_n` are *consecutive* when no term of `F_n` lies strictly between
them. By the neighbour property this happens exactly when `b c - a d = 1` and `b + d > n`. The
forward direction compares `c / d` with the explicit successor `p / q` of `a / b`, the solution of
`b p - a q = 1` with `n - b < q ≤ n`: any term strictly between `a / b` and `p / q` would have
denominator at least `b + q > n`. The converse is the same denominator bound. Consequently the
middle one of three consecutive terms is the mediant of its neighbours, reduced to lowest terms.

## Main definitions

* `Nat.fareySeq n`: the Farey sequence `F_n`, as a `Finset ℚ`.

## Main results

* `Nat.mem_fareySeq`: `x ∈ F_n ↔ 0 ≤ x ∧ x ≤ 1 ∧ x.den ≤ n`.
* `Nat.fareySeq_mono`: `F_m ⊆ F_n` for `m ≤ n`.
* `Nat.one_sub_mem_fareySeq_iff`: `1 - x ∈ F_n ↔ x ∈ F_n`.
* `Nat.card_fareySeq`: `#F_n = 1 + ∑ k ∈ Finset.Icc 1 n, φ k` for `n ≠ 0`.
* `Nat.lt_and_forall_mem_fareySeq_notMem_Ioo_iff`: two terms `x < y` of `F_n` are consecutive
  exactly when `y.num * x.den - x.num * y.den = 1` and `n < x.den + y.den`.
* `Nat.num_mul_den_sub_num_mul_den_eq_one_of_mem_fareySeq`,
  `Nat.lt_den_add_den_of_mem_fareySeq`: the neighbour property of Farey sequences.
* `Nat.mediant_eq_of_mem_fareySeq`: the mediant property of Farey sequences.

## References

* A. Hatcher, *Topology of Numbers*, Section 1.1, Proposition 1.1, and Section 1.2.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Chapter III.
-/

public section

open Finset

namespace Nat

variable {m n : ℕ} {x y z : ℚ}

/-- The Farey sequence `F_n`: the finite set of rational numbers in `[0, 1]` whose denominator in
lowest terms is at most `n`. -/
def fareySeq (n : ℕ) : Finset ℚ :=
  (Icc 1 n).biUnion fun k : ℕ ↦ (range (k + 1)).image fun h : ℕ ↦ (h : ℚ) / k

/-- A rational number `x` in `[0, 1]` is the fraction `|x.num| / x.den`, and `|x.num| ≤ x.den`. -/
private theorem natAbs_num_le_den_and_div_eq (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x.num.natAbs ≤ x.den ∧ ((x.num.natAbs : ℕ) : ℚ) / x.den = x := by
  have hnum0 : 0 ≤ x.num := Rat.num_nonneg.2 h0
  have hle := Rat.num_le_denom_iff.2 h1
  refine ⟨by omega, ?_⟩
  rw [Nat.cast_natAbs, abs_of_nonneg hnum0, Rat.num_div_den]

/-- A rational number belongs to `F_n` exactly when it lies in `[0, 1]` and its denominator is at
most `n`. -/
@[simp]
theorem mem_fareySeq : x ∈ fareySeq n ↔ 0 ≤ x ∧ x ≤ 1 ∧ x.den ≤ n := by
  simp only [fareySeq, mem_biUnion, mem_Icc, mem_image, mem_range]
  constructor
  · rintro ⟨k, ⟨hk1, hkn⟩, h, hh, rfl⟩
    have hkpos : 0 < k := Nat.lt_of_succ_le hk1
    have hk0 : (0 : ℚ) < k := Nat.cast_pos.2 hkpos
    refine ⟨div_nonneg (Nat.cast_nonneg h) (Nat.cast_nonneg k),
      (div_le_one hk0).2 (by exact_mod_cast Nat.lt_succ_iff.1 hh), ?_⟩
    have hdvd : ((h : ℚ) / k).den ∣ k :=
      (Rat.den_dvd_iff_exists_eq_intCast_div hkpos.ne').2
        ⟨(h : ℤ), by rw [Int.cast_natCast]⟩
    exact (Nat.le_of_dvd hkpos hdvd).trans hkn
  · rintro ⟨h0, h1, hden⟩
    obtain ⟨hle, hdiv⟩ := natAbs_num_le_den_and_div_eq h0 h1
    exact ⟨x.den, ⟨Nat.succ_le_of_lt x.den_pos, hden⟩, x.num.natAbs, Nat.lt_succ_iff.2 hle, hdiv⟩

/-- `F_0` is empty. -/
@[simp]
theorem fareySeq_zero : fareySeq 0 = ∅ := by
  simp [fareySeq]

/-- `0` belongs to `F_n` for `n ≠ 0`. -/
theorem zero_mem_fareySeq (hn : n ≠ 0) : (0 : ℚ) ∈ fareySeq n := by
  simpa using Nat.one_le_iff_ne_zero.2 hn

/-- `1` belongs to `F_n` for `n ≠ 0`. -/
theorem one_mem_fareySeq (hn : n ≠ 0) : (1 : ℚ) ∈ fareySeq n := by
  simpa using Nat.one_le_iff_ne_zero.2 hn

/-- The Farey sequences increase with `n`. -/
theorem fareySeq_mono : Monotone fareySeq := by
  intro m n hmn
  rw [fareySeq, fareySeq]
  exact biUnion_subset_biUnion_of_subset_left _ (Icc_subset_Icc_right hmn)

/-- The Farey sequence is symmetric under `x ↦ 1 - x`. -/
theorem one_sub_mem_fareySeq_iff : 1 - x ∈ fareySeq n ↔ x ∈ fareySeq n := by
  simp [sub_nonneg, and_left_comm]

/-- `F_1 = {0, 1}`. -/
@[simp]
theorem fareySeq_one : fareySeq 1 = {0, 1} := by
  simp [fareySeq, range_add_one, pair_comm]

/-- For `k ≥ 2`, the rational numbers in `[0, 1]` of denominator `k` are the fractions `h / k`
with `0 ≤ h < k` prime to `k`. -/
theorem exists_mem_filter_coprime_div_eq_iff {k : ℕ} (hk : 2 ≤ k) :
    (∃ h ∈ (range k).filter k.Coprime, (h : ℚ) / k = x) ↔ 0 ≤ x ∧ x ≤ 1 ∧ x.den = k := by
  have hk0 : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨hhk, hcop⟩ := mem_filter.1 hh
    refine ⟨div_nonneg (Nat.cast_nonneg h) (Nat.cast_nonneg k),
      (div_le_one hk0).2 (by exact_mod_cast (mem_range.1 hhk).le), ?_⟩
    have hden := Rat.den_div_eq_of_coprime (a := h) (b := k) (by exact_mod_cast hk0)
      (by simpa only [Int.natAbs_natCast] using hcop.symm)
    rw [Int.cast_natCast, Int.cast_natCast] at hden
    exact_mod_cast hden
  · rintro ⟨h0, h1, rfl⟩
    obtain ⟨hle, hdiv⟩ := natAbs_num_le_den_and_div_eq h0 h1
    have hne : x.num.natAbs ≠ x.den := fun he ↦ by
      have hred := x.reduced
      rw [he, Nat.coprime_self] at hred
      omega
    exact ⟨x.num.natAbs, mem_filter.2 ⟨mem_range.2 (lt_of_le_of_ne hle hne), x.reduced.symm⟩, hdiv⟩

/-- **The passage from `F_n` to `F_{n + 1}`.** For `n ≠ 0`, the terms of `F_{n + 1}` that are not
in `F_n` are the fractions `h / (n + 1)` with `0 ≤ h < n + 1` prime to `n + 1`. -/
theorem fareySeq_succ (hn : n ≠ 0) :
    fareySeq (n + 1) = fareySeq n ∪
      ((range (n + 1)).filter (n + 1).Coprime).image fun h : ℕ ↦ (h : ℚ) / ((n + 1 : ℕ) : ℚ) := by
  have hn2 : 2 ≤ n + 1 := by omega
  ext x
  simp only [mem_union, mem_fareySeq, mem_image, exists_mem_filter_coprime_div_eq_iff hn2]
  rw [Nat.le_iff_lt_or_eq, Nat.lt_succ_iff]
  tauto

/-- The fractions `h / k` with `0 ≤ h < k` prime to `k` are `φ(k)` in number. -/
theorem card_image_filter_coprime_div (k : ℕ) :
    #(((range k).filter k.Coprime).image fun h : ℕ ↦ (h : ℚ) / k) = φ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hinj : Function.Injective fun h : ℕ ↦ (h : ℚ) / k := fun a b hab ↦
      Nat.cast_injective ((div_left_inj₀ (Nat.cast_ne_zero.2 hk)).1 hab)
    rw [Finset.card_image_of_injective _ hinj, ← totient_eq_card_coprime]

/-- For `n ≠ 0`, `F_{n + 1}` has `φ(n + 1)` more terms than `F_n`. -/
theorem card_fareySeq_succ (hn : n ≠ 0) : #(fareySeq (n + 1)) = #(fareySeq n) + φ (n + 1) := by
  have hdisj : Disjoint (fareySeq n)
      (((range (n + 1)).filter (n + 1).Coprime).image
        fun h : ℕ ↦ (h : ℚ) / ((n + 1 : ℕ) : ℚ)) := by
    refine disjoint_left.2 fun x hx hx' ↦ ?_
    have h1 := (mem_fareySeq.1 hx).2.2
    have h2 := ((exists_mem_filter_coprime_div_eq_iff (by omega)).1 (mem_image.1 hx')).2.2
    omega
  rw [fareySeq_succ hn, card_union_of_disjoint hdisj, card_image_filter_coprime_div]

/-- **The number of terms of a Farey sequence.** For `n ≠ 0`, `#F_n = 1 + ∑_{k = 1}^n φ(k)`. -/
theorem card_fareySeq (hn : n ≠ 0) : #(fareySeq n) = 1 + ∑ k ∈ Icc 1 n, φ k := by
  induction n, Nat.one_le_iff_ne_zero.2 hn using Nat.le_induction with
  | base => simp
  | succ n hn1 ih =>
    rw [card_fareySeq_succ (by omega), ih (by omega), sum_Icc_succ_top (by omega), add_assoc]

/-! ### Consecutive terms -/

/-- For `x < 1` in `F_n`, written `a / b` in lowest terms, the solution `p / q` of `b p - a q = 1`
with `n - b < q ≤ n` belongs to `F_n`. It is the successor of `x` in `F_n`. -/
private theorem exists_mem_fareySeq_num_mul_den_sub_num_mul_den_eq_one (hx : x ∈ fareySeq n)
    (hx1 : x < 1) : ∃ z ∈ fareySeq n, z.num * x.den - x.num * z.den = 1 ∧ n < x.den + z.den := by
  obtain ⟨hx0, -, hxn⟩ := mem_fareySeq.1 hx
  have ha0 : 0 ≤ x.num := Rat.num_nonneg.2 hx0
  have hab : x.num < x.den := by simpa using (Rat.lt_iff x 1).1 hx1
  have hb : (0 : ℤ) < x.den := Int.natCast_pos.2 x.den_pos
  obtain ⟨u, v, huv⟩ := Rat.isCoprime_num_den x
  -- Shift the solution `(v, -u)` of `b p - a q = 1` along `(a, b)` so that `n - b < q ≤ n`.
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = ((n : ℤ) + u) / x.den := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = -u + x.den * t := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℤ, p = v + x.num * t := ⟨_, rfl⟩
  have hmod := Int.emod_def ((n : ℤ) + u) x.den
  have hmod0 := Int.emod_nonneg ((n : ℤ) + u) hb.ne'
  have hmodlt := Int.emod_lt_of_pos ((n : ℤ) + u) hb
  rw [← ht] at hmod
  have : q ≤ n := by omega
  have : (n : ℤ) < x.den + q := by omega
  have hq0 : 0 < q := by omega
  have hdet : x.den * p - x.num * q = 1 := by rw [hp, hq]; linear_combination huv
  have hcop : Nat.Coprime p.natAbs q.natAbs := by
    have : IsCoprime p q := ⟨x.den, -x.num, by linear_combination hdet⟩
    rwa [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs] at this
  have hnum := Rat.num_div_eq_of_coprime hq0 hcop
  have hden := Rat.den_div_eq_of_coprime hq0 hcop
  have hp0 : 0 ≤ p := by nlinarith
  have hpq : p ≤ q := by nlinarith
  refine ⟨p / q, mem_fareySeq.2 ⟨div_nonneg (by exact_mod_cast hp0) (by exact_mod_cast hq0.le),
    div_le_one_of_le₀ (by exact_mod_cast hpq) (by exact_mod_cast hq0.le), by omega⟩, ?_, by omega⟩
  rw [hnum, hden]
  linear_combination hdet

/-- **Consecutive terms of a Farey sequence.** Two terms `x = a / b` and `y = c / d` of `F_n`, in
lowest terms, satisfy `x < y` with no term of `F_n` strictly between them exactly when
`b c - a d = 1` and `b + d > n`. -/
theorem lt_and_forall_mem_fareySeq_notMem_Ioo_iff (hx : x ∈ fareySeq n) (hy : y ∈ fareySeq n) :
    (x < y ∧ ∀ z ∈ fareySeq n, z ∉ Set.Ioo x y) ↔
      y.num * x.den - x.num * y.den = 1 ∧ n < x.den + y.den := by
  have hyn := (mem_fareySeq.1 hy).2.2
  constructor
  · rintro ⟨hxy, hcons⟩
    obtain ⟨z, hz, hdet, hlt⟩ := exists_mem_fareySeq_num_mul_den_sub_num_mul_den_eq_one hx
      (hxy.trans_le (mem_fareySeq.1 hy).2.1)
    have hxz : x < z := (Rat.lt_iff x z).2 (by omega)
    -- `y ≤ z` since `z` is a term above `x`; and `y < z` would force `y.den ≥ b + z.den > n`.
    rcases (not_lt.1 fun hzy ↦ hcons z hz ⟨hxz, hzy⟩).eq_or_lt with rfl | hyz
    · exact ⟨hdet, hlt⟩
    · have := Rat.den_add_den_le_den_of_mem_Ioo hdet ⟨hxy, hyz⟩
      omega
  · rintro ⟨hdet, hlt⟩
    refine ⟨(Rat.lt_iff x y).2 (by omega), fun z hz hzI ↦ ?_⟩
    have := Rat.den_add_den_le_den_of_mem_Ioo hdet hzI
    have := (mem_fareySeq.1 hz).2.2
    omega

/-- **The neighbour property of Farey sequences.** If `x = a / b < y = c / d` are consecutive
terms of `F_n`, in lowest terms, then `b c - a d = 1`. -/
theorem num_mul_den_sub_num_mul_den_eq_one_of_mem_fareySeq (hx : x ∈ fareySeq n)
    (hy : y ∈ fareySeq n) (hxy : x < y) (hcons : ∀ z ∈ fareySeq n, z ∉ Set.Ioo x y) :
    y.num * x.den - x.num * y.den = 1 :=
  ((lt_and_forall_mem_fareySeq_notMem_Ioo_iff hx hy).1 ⟨hxy, hcons⟩).1

/-- **The neighbour property of Farey sequences.** If `x = a / b < y = c / d` are consecutive
terms of `F_n`, in lowest terms, then `b + d > n`. -/
theorem lt_den_add_den_of_mem_fareySeq (hx : x ∈ fareySeq n) (hy : y ∈ fareySeq n) (hxy : x < y)
    (hcons : ∀ z ∈ fareySeq n, z ∉ Set.Ioo x y) : n < x.den + y.den :=
  ((lt_and_forall_mem_fareySeq_notMem_Ioo_iff hx hy).1 ⟨hxy, hcons⟩).2

/-- **The mediant property of Farey sequences.** If `x < y < z` are three consecutive terms of
`F_n`, then `y` is the mediant of `x` and `z`: writing `x = a / b` and `z = e / f` in lowest terms,
`y = (a + e) / (b + f)`. The fraction `(a + e) / (b + f)` need not be in lowest terms. -/
theorem mediant_eq_of_mem_fareySeq (hx : x ∈ fareySeq n) (hy : y ∈ fareySeq n)
    (hz : z ∈ fareySeq n) (hxy : x < y) (hyz : y < z)
    (hcons₁ : ∀ w ∈ fareySeq n, w ∉ Set.Ioo x y) (hcons₂ : ∀ w ∈ fareySeq n, w ∉ Set.Ioo y z) :
    Rat.mediant x z = y := by
  rw [Rat.mediant_eq_iff, num_mul_den_sub_num_mul_den_eq_one_of_mem_fareySeq hx hy hxy hcons₁,
    num_mul_den_sub_num_mul_den_eq_one_of_mem_fareySeq hy hz hyz hcons₂]

/-! ### Examples -/

/-- `F_3 = {0, 1 / 3, 1 / 2, 2 / 3, 1}`. -/
example : fareySeq 3 = {0, 1 / 3, 1 / 2, 2 / 3, 1} := by
  decide +kernel

/-- `2 / 4 = 1 / 2` is a single term of `F_2`: a Farey sequence is a set of rational numbers, not
of pairs. -/
example : (2 / 4 : ℚ) ∈ fareySeq 2 ∧ #(fareySeq 2) = 3 := by
  decide +kernel

/-- `F_7` has `19` terms. -/
example : #(fareySeq 7) = 19 := by
  rw [card_fareySeq (by norm_num)]
  decide +kernel

/-- There are `3003` reduced fractions strictly between `0` and `1` with denominator below
`100`. -/
example : #(fareySeq 99) - 2 = 3003 := by
  rw [card_fareySeq (by norm_num)]
  decide +kernel

/-- In `F_7`, `2 / 5` and `3 / 7` are consecutive: `5 * 3 - 2 * 7 = 1` and `5 + 7 > 7`. -/
example : (2 / 5 : ℚ) < 3 / 7 ∧ ∀ z ∈ fareySeq 7, z ∉ Set.Ioo (2 / 5 : ℚ) (3 / 7) := by
  have h25 : ((2 : ℚ) / 5).num = 2 ∧ ((2 : ℚ) / 5).den = 5 := by decide +kernel
  have h37 : ((3 : ℚ) / 7).num = 3 ∧ ((3 : ℚ) / 7).den = 7 := by decide +kernel
  rw [lt_and_forall_mem_fareySeq_notMem_Ioo_iff (by decide +kernel) (by decide +kernel), h25.1,
    h25.2, h37.1, h37.2]
  norm_num

/-- The bound `b + d > n` is needed: `5 * 1 - 2 * 2 = 1`, but the term `3 / 7` of `F_7` lies
strictly between `2 / 5` and `1 / 2`, where `5 + 2 ≤ 7`. -/
example : ((1 : ℚ) / 2).num * ((2 : ℚ) / 5).den - ((2 : ℚ) / 5).num * ((1 : ℚ) / 2).den = 1 ∧
    (3 / 7 : ℚ) ∈ fareySeq 7 ∧ (3 / 7 : ℚ) ∈ Set.Ioo (2 / 5) (1 / 2) :=
  ⟨by decide +kernel, by decide +kernel, by norm_num⟩

/-- In `F_7`, the middle one of the consecutive terms `1 / 5`, `1 / 4`, `2 / 7` is the mediant
`(1 + 2) / (5 + 7) = 3 / 12`, which is not in lowest terms. -/
example : Rat.mediant (1 / 5) (2 / 7) = 1 / 4 := by
  have h15 : ((1 : ℚ) / 5).num = 1 ∧ ((1 : ℚ) / 5).den = 5 := by decide +kernel
  have h14 : ((1 : ℚ) / 4).num = 1 ∧ ((1 : ℚ) / 4).den = 4 := by decide +kernel
  have h27 : ((2 : ℚ) / 7).num = 2 ∧ ((2 : ℚ) / 7).den = 7 := by decide +kernel
  have hcons {x y : ℚ} (hx : x ∈ fareySeq 7) (hy : y ∈ fareySeq 7)
      (h : y.num * x.den - x.num * y.den = 1 ∧ 7 < x.den + y.den) :=
    (lt_and_forall_mem_fareySeq_notMem_Ioo_iff hx hy).2 h
  have h₁ := hcons (x := 1 / 5) (y := 1 / 4) (by decide +kernel) (by decide +kernel)
    (by rw [h15.1, h15.2, h14.1, h14.2]; norm_num)
  have h₂ := hcons (x := 1 / 4) (y := 2 / 7) (by decide +kernel) (by decide +kernel)
    (by rw [h14.1, h14.2, h27.1, h27.2]; norm_num)
  exact mediant_eq_of_mem_fareySeq (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₁.1 h₂.1 h₁.2 h₂.2

end Nat
