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

/-!
# Lacunary finite sums and separated signed sums

Let `s` be a finite subset of a linear order and `f` a function on it. If a product or sum
over `s` has trivial factors above some `y ∈ s`, it splits into the factor at `y` and the
product or sum over the elements of `s` below `y`.

If `f` is positive on `s` and `B`-lacunary there, `B * f x ≤ f y` whenever `x < y` in `s`, then
the finite geometric bound `(B - 1) * ∑ x ∈ s with x < y, f x < f y` holds for every `y ∈ s`.
For `B ≥ 3` this gives the separation `2 * ∑ x ∈ s with x < y, f x < f y`. Under that
separation an integer signed sum `∑ x ∈ s, ε x * f x` with digits `|ε x| ≤ 1` determines its
digits on `s`, since the largest index at which two digit vectors differ would carry a term
larger than all the smaller terms together.

These are the frequency computations behind Riesz products on lacunary sets of integers.

## Main results

* `Finset.prod_eq_mul_prod_filter_lt_of_forall_gt_eq_one`,
  `Finset.sum_eq_add_sum_filter_lt_of_forall_gt_eq_zero`: splitting off the largest
  nontrivial factor or term.
* `Finset.sub_one_mul_sum_filter_lt_lt`: the geometric bound for lacunary finite sets.
* `Finset.two_mul_sum_filter_lt_lt_of_three_le`: separation for ratio at least three.
* `Finset.eqOn_of_sum_mul_eq_sum_mul`: uniqueness of separated signed sums.
-/

public section

namespace Finset

/-- If every factor of `f` at an element of `s` above `y ∈ s` is trivial, the product over `s`
is `f y` times the product over the elements of `s` below `y`. -/
@[to_additive /-- If every term of `f` at an element of `s` above `y ∈ s` vanishes, the sum over
`s` is `f y` plus the sum over the elements of `s` below `y`. -/]
theorem prod_eq_mul_prod_filter_lt_of_forall_gt_eq_one {α M : Type*} [LinearOrder α]
    [CommMonoid M] {s : Finset α} {y : α} (hy : y ∈ s) {f : α → M}
    (hf : ∀ x ∈ s, y < x → f x = 1) :
    ∏ x ∈ s, f x = f y * ∏ x ∈ s with x < y, f x := by
  rw [← prod_filter_not_mul_prod_filter s (· < y)]
  congr 1
  refine prod_eq_single_of_mem y (mem_filter.2 ⟨hy, lt_irrefl y⟩) fun x hx hxy ↦ ?_
  rw [mem_filter, not_lt] at hx
  exact hf x hx.1 (hx.2.lt_of_ne' hxy)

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

/-- **Uniqueness of separated signed sums.** If every `f y` with `y ∈ s` exceeds twice the sum
of the `f x` with `x ∈ s` and `x < y`, then a signed sum `∑ x ∈ s, ε x * f x` with integer digits
`|ε x| ≤ 1` determines its digits on `s`. -/
theorem eqOn_of_sum_mul_eq_sum_mul {α : Type*} [LinearOrder α] {s : Finset α} {f : α → ℤ}
    (hs : ∀ y ∈ s, 2 * ∑ x ∈ s with x < y, f x < f y) {ε ε' : α → ℤ}
    (hε : ∀ x ∈ s, |ε x| ≤ 1) (hε' : ∀ x ∈ s, |ε' x| ≤ 1)
    (h : ∑ x ∈ s, ε x * f x = ∑ x ∈ s, ε' x * f x) : Set.EqOn ε ε' s := by
  classical
  -- The weights are positive: below the least nonpositive one all weights would be positive.
  have hpos : ∀ x ∈ s, 0 < f x := by
    by_contra! hneg
    obtain ⟨x, hx, hfx⟩ := hneg
    have hD : (s.filter (f · ≤ 0)).Nonempty := ⟨x, mem_filter.2 ⟨hx, hfx⟩⟩
    obtain ⟨hz, hfz⟩ := mem_filter.1 ((s.filter (f · ≤ 0)).min'_mem hD)
    have hS : 0 ≤ ∑ x ∈ s with x < (s.filter (f · ≤ 0)).min' hD, f x := by
      refine sum_nonneg fun x hx ↦ ?_
      obtain ⟨hxs, hxlt⟩ := mem_filter.1 hx
      by_contra! hfx
      exact hxlt.not_ge (min'_le _ x (mem_filter.2 ⟨hxs, hfx.le⟩))
    linarith [hs _ hz]
  -- Compare the digits at the largest index where they differ.
  intro x₀ hx₀
  by_contra hne₀
  have hD : (s.filter fun x ↦ ε x ≠ ε' x).Nonempty := ⟨x₀, mem_filter.2 ⟨hx₀, hne₀⟩⟩
  set y := (s.filter fun x ↦ ε x ≠ ε' x).max' hD
  obtain ⟨hy, hne⟩ := mem_filter.1 ((s.filter fun x ↦ ε x ≠ ε' x).max'_mem hD)
  have hsplit := sum_eq_add_sum_filter_lt_of_forall_gt_eq_zero hy
    (f := fun x ↦ (ε x - ε' x) * f x) fun x hx hyx ↦ by
      have hx' : ε x = ε' x := by
        by_contra hx'
        exact (not_le.2 hyx) (le_max' _ x (mem_filter.2 ⟨hx, hx'⟩))
      rw [hx', sub_self, zero_mul]
  have hzero : ∑ x ∈ s, (ε x - ε' x) * f x = 0 := by
    simp only [sub_mul, sum_sub_distrib, h, sub_self]
  have hbound : |∑ x ∈ s with x < y, (ε x - ε' x) * f x| ≤ 2 * ∑ x ∈ s with x < y, f x := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx ↦ ?_)
    have hx := (mem_filter.1 hx).1
    rw [abs_mul, abs_of_pos (hpos x hx)]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hε x hx, hε' x hx]))
      (hpos x hx).le
  have hy1 : 1 ≤ |ε y - ε' y| := Int.one_le_abs (sub_ne_zero.2 hne)
  have hyy : f y ≤ |(ε y - ε' y) * f y| := by
    rw [abs_mul, abs_of_pos (hpos y hy)]
    exact le_mul_of_one_le_left (hpos y hy).le hy1
  rw [hsplit, add_eq_zero_iff_eq_neg] at hzero
  rw [hzero, abs_neg] at hyy
  linarith [hs y hy]

end Finset
