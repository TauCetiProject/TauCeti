/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Lemmas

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

## Main definitions

* `Nat.fareySeq n`: the Farey sequence `F_n`, as a `Finset ℚ`.

## Main results

* `Nat.mem_fareySeq`: `x ∈ F_n ↔ 0 ≤ x ∧ x ≤ 1 ∧ x.den ≤ n`.
* `Nat.fareySeq_mono`: `F_m ⊆ F_n` for `m ≤ n`.
* `Nat.one_sub_mem_fareySeq_iff`: `1 - x ∈ F_n ↔ x ∈ F_n`.
* `Nat.card_fareySeq`: `#F_n = 1 + ∑ k ∈ Finset.Icc 1 n, φ k` for `n ≠ 0`.

## References

* A. Hatcher, *Topology of Numbers*, Section 1.2.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Chapter III.
-/

public section

open Finset

namespace Nat

variable {m n : ℕ} {x : ℚ}

/-- The Farey sequence `F_n`: the finite set of rational numbers in `[0, 1]` whose denominator in
lowest terms is at most `n`. -/
def fareySeq (n : ℕ) : Finset ℚ :=
  (Icc 1 n).biUnion fun k : ℕ ↦ (range (k + 1)).image fun h : ℕ ↦ (h : ℚ) / k

/-- A rational number belongs to `F_n` exactly when it lies in `[0, 1]` and its denominator is at
most `n`. -/
@[simp]
theorem mem_fareySeq : x ∈ fareySeq n ↔ 0 ≤ x ∧ x ≤ 1 ∧ x.den ≤ n := by
  simp only [fareySeq, mem_biUnion, mem_Icc, mem_image, mem_range]
  constructor
  · rintro ⟨k, ⟨hk1, hkn⟩, h, hh, rfl⟩
    have hk0 : (0 : ℚ) < k := by exact_mod_cast hk1
    refine ⟨div_nonneg (Nat.cast_nonneg h) (Nat.cast_nonneg k),
      (div_le_one hk0).2 (by exact_mod_cast Nat.lt_succ_iff.1 hh), ?_⟩
    have hdvd : ((h : ℚ) / k).den ∣ k := by
      have h1 := Rat.den_dvd (h : ℤ) (k : ℤ)
      rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at h1
      exact Int.natCast_dvd_natCast.1 h1
    exact (Nat.le_of_dvd hk1 hdvd).trans hkn
  · rintro ⟨h0, h1, hden⟩
    have hd0 : (0 : ℚ) < x.den := Nat.cast_pos.2 x.den_pos
    have hnum0 : 0 ≤ x.num := Rat.num_nonneg.2 h0
    have hnum : (x.num : ℚ) ≤ x.den := by
      have h := (Rat.mul_den_eq_num x).symm
      rw [h]
      exact mul_le_of_le_one_left hd0.le h1
    refine ⟨x.den, ⟨x.den_pos, hden⟩, x.num.toNat, ?_, ?_⟩
    · have h2 : x.num ≤ x.den := by exact_mod_cast hnum
      omega
    · have hcast : ((x.num.toNat : ℕ) : ℚ) = x.num := by
        exact_mod_cast congrArg (Int.cast : ℤ → ℚ) (Int.toNat_of_nonneg hnum0)
      rw [hcast, Rat.num_div_den]

/-- `F_0` is empty. -/
@[simp]
theorem fareySeq_zero : fareySeq 0 = ∅ := by
  ext x
  have := x.den_pos
  simp only [mem_fareySeq, notMem_empty, iff_false]
  omega

/-- `0` belongs to `F_n` for `n ≠ 0`. -/
theorem zero_mem_fareySeq (hn : n ≠ 0) : (0 : ℚ) ∈ fareySeq n := by
  simpa using Nat.one_le_iff_ne_zero.2 hn

/-- `1` belongs to `F_n` for `n ≠ 0`. -/
theorem one_mem_fareySeq (hn : n ≠ 0) : (1 : ℚ) ∈ fareySeq n := by
  simpa using Nat.one_le_iff_ne_zero.2 hn

/-- The Farey sequences increase with `n`. -/
theorem fareySeq_mono : Monotone fareySeq := fun _ _ hmn _ hx ↦ by
  rw [mem_fareySeq] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.trans hmn⟩

/-- The Farey sequence is symmetric under `x ↦ 1 - x`. -/
theorem one_sub_mem_fareySeq_iff : 1 - x ∈ fareySeq n ↔ x ∈ fareySeq n := by
  have hden : (1 - x).den = x.den := by
    have h := Rat.add_intCast_den (-x) 1
    rwa [Int.cast_one, neg_add_eq_sub, Rat.neg_den] at h
  rw [mem_fareySeq, mem_fareySeq, hden, sub_nonneg, sub_le_self_iff]
  tauto

/-- `F_1 = {0, 1}`. -/
@[simp]
theorem fareySeq_one : fareySeq 1 = {0, 1} := by
  ext x
  rw [mem_fareySeq, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h0, h1, hd⟩
    obtain ⟨z, rfl⟩ : ∃ z : ℤ, x = z :=
      ⟨x.num, (Rat.intCast_num_of_den_eq_one (le_antisymm hd x.den_pos)).symm⟩
    have hz0 : 0 ≤ z := by exact_mod_cast h0
    have hz1 : z ≤ 1 := by exact_mod_cast h1
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> simp
  · rintro (rfl | rfl) <;> simp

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
    have hd0 : (0 : ℚ) < x.den := Nat.cast_pos.2 x.den_pos
    have hnum0 : 0 ≤ x.num := Rat.num_nonneg.2 h0
    have hcast : ((x.num.natAbs : ℕ) : ℚ) = x.num := by
      rw [← Int.cast_natCast (R := ℚ) x.num.natAbs, Int.natAbs_of_nonneg hnum0]
    have hle : x.num.natAbs ≤ x.den := by
      have h2 : (x.num : ℚ) ≤ x.den := by
        rw [← Rat.mul_den_eq_num x]
        exact mul_le_of_le_one_left hd0.le h1
      rw [← hcast] at h2
      exact_mod_cast h2
    have hne : x.num.natAbs ≠ x.den := fun he ↦ by
      have hred := x.reduced
      rw [he, Nat.coprime_self] at hred
      omega
    refine ⟨x.num.natAbs, mem_filter.2 ⟨mem_range.2 (lt_of_le_of_ne hle hne), x.reduced.symm⟩, ?_⟩
    rw [hcast, Rat.num_div_den]

/-- **The passage from `F_n` to `F_{n + 1}`.** For `n ≠ 0`, the terms of `F_{n + 1}` that are not
in `F_n` are the fractions `h / (n + 1)` with `0 ≤ h < n + 1` prime to `n + 1`. -/
theorem fareySeq_succ (hn : n ≠ 0) :
    fareySeq (n + 1) = fareySeq n ∪
      ((range (n + 1)).filter (n + 1).Coprime).image fun h : ℕ ↦ (h : ℚ) / ((n + 1 : ℕ) : ℚ) := by
  ext x
  rw [mem_union, mem_fareySeq, mem_fareySeq, mem_image,
    exists_mem_filter_coprime_div_eq_iff (by omega)]
  constructor
  · rintro ⟨h0, h1, hd⟩
    rcases Nat.lt_or_ge x.den (n + 1) with hlt | hge
    · exact Or.inl ⟨h0, h1, Nat.lt_succ_iff.1 hlt⟩
    · exact Or.inr ⟨h0, h1, le_antisymm hd hge⟩
  · rintro (⟨h0, h1, hd⟩ | ⟨h0, h1, hd⟩)
    · exact ⟨h0, h1, hd.trans n.le_succ⟩
    · exact ⟨h0, h1, hd.le⟩

/-- **The number of terms of a Farey sequence.** For `n ≠ 0`, `#F_n = 1 + ∑_{k = 1}^n φ(k)`. -/
theorem card_fareySeq (hn : n ≠ 0) : #(fareySeq n) = 1 + ∑ k ∈ Icc 1 n, φ k := by
  induction n, Nat.one_le_iff_ne_zero.2 hn using Nat.le_induction with
  | base => simp
  | succ n hn1 ih =>
    have hinj : Function.Injective fun h : ℕ ↦ (h : ℚ) / ((n + 1 : ℕ) : ℚ) := fun a b hab ↦
      Nat.cast_injective ((div_left_inj₀ (Nat.cast_ne_zero.2 n.succ_ne_zero)).1 hab)
    have hdisj : Disjoint (fareySeq n)
        (((range (n + 1)).filter (n + 1).Coprime).image
          fun h : ℕ ↦ (h : ℚ) / ((n + 1 : ℕ) : ℚ)) := by
      refine disjoint_left.2 fun x hx hx' ↦ ?_
      have h1 := (mem_fareySeq.1 hx).2.2
      have h2 := ((exists_mem_filter_coprime_div_eq_iff (by omega)).1 (mem_image.1 hx')).2.2
      omega
    rw [fareySeq_succ (by omega), card_union_of_disjoint hdisj, ih (by omega),
      Finset.card_image_of_injective _ hinj, ← totient_eq_card_coprime, sum_Icc_succ_top (by omega),
      add_assoc]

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

end Nat
