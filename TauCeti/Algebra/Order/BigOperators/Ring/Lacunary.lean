/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.BigOperators.Finset.Filter.Lt

/-!
# Lacunary finite sums and separated signed sums

Let `s` be a finite subset of a linear order and `f` a nonnegative function on it. A signed sum
`∑ x ∈ s, δ x * f x` with bounded digits `|δ x| ≤ c`, not all zero, splits at the largest index
`y` with a nonzero digit into the term at `y` and a tail bounded by `c * ∑ x ∈ s with x < y, f x`.

If `f` is positive on `s` and `B`-lacunary there, `B * f x ≤ f y` whenever `x < y` in `s`, then
the finite geometric bound `(B - 1) * ∑ x ∈ s with x < y, f x < f y` holds for every `y ∈ s`.
For `B ≥ 3` this gives the separation `2 * ∑ x ∈ s with x < y, f x < f y`, also for integer
weights that are `B`-lacunary after casting to an ordered ring. Under that
separation an integer signed sum `∑ x ∈ s, ε x * f x` with digits `|ε x| ≤ 1` determines its
digits on `s`, since the largest index at which two digit vectors differ would carry a term
larger than all the smaller terms together.

These are the frequency computations behind Riesz products on lacunary sets of integers.

## Main results

* `Finset.exists_sum_mul_eq_mul_add_sum_filter_lt`: splitting a signed sum at its largest
  nonzero digit, with the bound on the tail.
* `Finset.sub_one_mul_sum_filter_lt_lt`: the geometric bound for lacunary finite sets.
* `Finset.two_mul_sum_filter_lt_lt_of_three_le`,
  `Finset.two_mul_sum_filter_lt_lt_of_three_le_intCast`: separation for ratio at least three.
* `Finset.eqOn_of_sum_mul_eq_sum_mul`: uniqueness of separated signed sums.
-/

public section

namespace Finset

/-- **The largest nonzero digit of a signed sum.** If `f` is nonnegative on `s` and the digits
`δ x` with `x ∈ s` satisfy `|δ x| ≤ c` and are not all zero, then at the largest `y ∈ s` with
`δ y ≠ 0` the signed sum `∑ x ∈ s, δ x * f x` splits into `δ y * f y` and the sum over the smaller
elements of `s`, whose absolute value is at most `c` times the sum of the `f x` with `x < y`. -/
theorem exists_sum_mul_eq_mul_add_sum_filter_lt {α R : Type*} [LinearOrder α] [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] {s : Finset α} {f δ : α → R} {c : R}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hδ : ∀ x ∈ s, |δ x| ≤ c) (hne : ∃ x ∈ s, δ x ≠ 0) :
    ∃ y ∈ s, δ y ≠ 0 ∧
      ∑ x ∈ s, δ x * f x = δ y * f y + ∑ x ∈ s with x < y, δ x * f x ∧
      |∑ x ∈ s with x < y, δ x * f x| ≤ c * ∑ x ∈ s with x < y, f x := by
  classical
  obtain ⟨x₀, hx₀, hδx₀⟩ := hne
  have hD : (s.filter (δ · ≠ 0)).Nonempty := ⟨x₀, mem_filter.2 ⟨hx₀, hδx₀⟩⟩
  obtain ⟨hy, hδy⟩ := mem_filter.1 ((s.filter (δ · ≠ 0)).max'_mem hD)
  refine ⟨_, hy, hδy, sum_eq_add_sum_filter_lt_of_forall_gt_eq_zero hy fun x hx hyx ↦ ?_, ?_⟩
  · rw [not_not.1 fun hx' ↦ (not_le.2 hyx) (le_max' _ x (mem_filter.2 ⟨hx, hx'⟩)), zero_mul]
  · rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx ↦ ?_)
    have hx := (mem_filter.1 hx).1
    rw [abs_mul, abs_of_nonneg (hf x hx)]
    exact mul_le_mul_of_nonneg_right (hδ x hx) (hf x hx)

/-- **Lacunary finite sums.** If `f` is positive on the finite set `s` and `B`-lacunary there,
`B * f x ≤ f y` whenever `x < y` in `s`, then every `f y` with `y ∈ s` exceeds `B - 1` times the
sum of the `f x` with `x ∈ s` and `x < y`. -/
theorem sub_one_mul_sum_filter_lt_lt {α R : Type*} [LinearOrder α] [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {s : Finset α} {f : α → R} {B : R} (hpos : ∀ x ∈ s, 0 < f x)
    (hB : ∀ x ∈ s, ∀ y ∈ s, x < y → B * f x ≤ f y) {y : α} (hy : y ∈ s) :
    (B - 1) * ∑ x ∈ s with x < y, f x < f y := by
  classical
  induction s using Finset.induction_on_max generalizing y with
  | empty => simp at hy
  | insert a s ha ih =>
    have hpos' : ∀ x ∈ s, 0 < f x := fun x hx ↦ hpos x (mem_insert_of_mem hx)
    have hB' : ∀ x ∈ s, ∀ y ∈ s, x < y → B * f x ≤ f y := fun x hx y hy ↦
      hB x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    rcases mem_insert.1 hy with rfl | hy
    · -- Below the new maximum `y` lie exactly the elements of `s`; split off their maximum `b`.
      simp only [filter_insert, lt_irrefl, ite_false, filter_true_of_mem ha]
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simpa using hpos y (mem_insert_self y ∅)
      have hb := s.max'_mem hne
      rw [sum_eq_add_sum_filter_lt_of_forall_gt_eq_zero hb fun x hx hbx ↦
        absurd (s.le_max' x hx) (not_le.2 hbx), mul_add]
      calc
        _ < (B - 1) * f (s.max' hne) + f (s.max' hne) := add_lt_add_right (ih hpos' hB' hb) _
        _ = B * f (s.max' hne) := by rw [sub_one_mul, sub_add_cancel]
        _ ≤ f y := hB _ (mem_insert_of_mem hb) y (mem_insert_self y s) (ha _ hb)
    · simp only [filter_insert, not_lt.2 (ha y hy).le, ite_false]
      exact ih hpos' hB' hy

/-- If `f` is positive on the finite set `s` and `B`-lacunary there with `3 ≤ B`, then every
`f y` with `y ∈ s` exceeds twice the sum of the `f x` with `x ∈ s` and `x < y`. -/
theorem two_mul_sum_filter_lt_lt_of_three_le {α R : Type*} [LinearOrder α] [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] {s : Finset α} {f : α → R} {B : R}
    (hpos : ∀ x ∈ s, 0 < f x) (hB3 : 3 ≤ B) (hB : ∀ x ∈ s, ∀ y ∈ s, x < y → B * f x ≤ f y)
    {y : α} (hy : y ∈ s) : 2 * ∑ x ∈ s with x < y, f x < f y := by
  have hS : 0 ≤ ∑ x ∈ s with x < y, f x := sum_nonneg fun x hx ↦ (hpos x (mem_filter.1 hx).1).le
  have h2 : (2 : R) ≤ B - 1 := le_sub_iff_add_le.2 (by norm_num [hB3])
  exact (mul_le_mul_of_nonneg_right h2 hS).trans_lt (sub_one_mul_sum_filter_lt_lt hpos hB hy)

/-- If the integer weights `f` are positive on the finite set `s` and `B`-lacunary there after
casting to an ordered ring `R`, for some `B ≥ 3`, then every `f y` with `y ∈ s` exceeds twice the
sum of the `f x` with `x ∈ s` and `x < y`. -/
theorem two_mul_sum_filter_lt_lt_of_three_le_intCast {α R : Type*} [LinearOrder α] [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] {s : Finset α} {f : α → ℤ} {B : R}
    (hpos : ∀ x ∈ s, 0 < f x) (hB3 : 3 ≤ B)
    (hB : ∀ x ∈ s, ∀ y ∈ s, x < y → B * (f x : R) ≤ f y) {y : α} (hy : y ∈ s) :
    2 * ∑ x ∈ s with x < y, f x < f y := by
  have h := two_mul_sum_filter_lt_lt_of_three_le (f := fun x ↦ (f x : R))
    (fun x hx ↦ Int.cast_pos.2 (hpos x hx)) hB3 hB hy
  exact_mod_cast h

/-- Separated weights are positive: below the least nonpositive weight all weights would be
positive, so that weight would exceed twice a nonnegative sum. -/
private theorem pos_of_forall_two_mul_sum_filter_lt_lt {α R : Type*} [LinearOrder α] [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] {s : Finset α} {f : α → R}
    (hs : ∀ y ∈ s, 2 * ∑ x ∈ s with x < y, f x < f y) : ∀ x ∈ s, 0 < f x := by
  classical
  by_contra! hneg
  obtain ⟨x, hx, hfx⟩ := hneg
  have hD : (s.filter (f · ≤ 0)).Nonempty := ⟨x, mem_filter.2 ⟨hx, hfx⟩⟩
  obtain ⟨hz, hfz⟩ := mem_filter.1 ((s.filter (f · ≤ 0)).min'_mem hD)
  have hS : 0 ≤ ∑ x ∈ s with x < (s.filter (f · ≤ 0)).min' hD, f x := by
    refine sum_nonneg fun x hx ↦ ?_
    obtain ⟨hxs, hxlt⟩ := mem_filter.1 hx
    by_contra! hfx
    exact hxlt.not_ge (min'_le _ x (mem_filter.2 ⟨hxs, hfx.le⟩))
  exact hfz.not_gt ((mul_nonneg zero_le_two hS).trans_lt (hs _ hz))

/-- **Uniqueness of separated signed sums.** If every `f y` with `y ∈ s` exceeds twice the sum
of the `f x` with `x ∈ s` and `x < y`, then a signed sum `∑ x ∈ s, ε x * f x` with integer digits
`|ε x| ≤ 1` determines its digits on `s`. -/
theorem eqOn_of_sum_mul_eq_sum_mul {α : Type*} [LinearOrder α] {s : Finset α} {f : α → ℤ}
    (hs : ∀ y ∈ s, 2 * ∑ x ∈ s with x < y, f x < f y) {ε ε' : α → ℤ}
    (hε : ∀ x ∈ s, |ε x| ≤ 1) (hε' : ∀ x ∈ s, |ε' x| ≤ 1)
    (h : ∑ x ∈ s, ε x * f x = ∑ x ∈ s, ε' x * f x) : Set.EqOn ε ε' s := by
  have hpos := pos_of_forall_two_mul_sum_filter_lt_lt hs
  -- Compare the digits at the largest index where they differ.
  intro x₀ hx₀
  by_contra hne₀
  obtain ⟨y, hy, hne, hsplit, hbound⟩ := exists_sum_mul_eq_mul_add_sum_filter_lt
    (δ := fun x ↦ ε x - ε' x) (c := 2) (fun x hx ↦ (hpos x hx).le)
    (fun x hx ↦ (abs_sub _ _).trans (by linarith [hε x hx, hε' x hx]))
    ⟨x₀, hx₀, sub_ne_zero.2 hne₀⟩
  have hzero : ∑ x ∈ s, (ε x - ε' x) * f x = 0 := by
    simp only [sub_mul, sum_sub_distrib, h, sub_self]
  have hyy : f y ≤ |(ε y - ε' y) * f y| := by
    rw [abs_mul, abs_of_pos (hpos y hy)]
    exact le_mul_of_one_le_left (hpos y hy).le (Int.one_le_abs hne)
  rw [hsplit, add_eq_zero_iff_eq_neg] at hzero
  rw [hzero, abs_neg] at hyy
  linarith [hs y hy]

end Finset
