/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.Order.BigOperators.Ring.Multiset

/-!
# Order bounds for q-Pochhammer products

For `0 ≤ x ≤ 1` and `0 ≤ q ≤ 1` in a partially ordered commutative ring, every factor
`1 - x q ^ i` of the finite q-Pochhammer product `(x; q)_n = ∏_{i < n} (1 - x q ^ i)` lies in
`[1 - x, 1]`. Hence `(1 - x) ^ n ≤ (x; q)_n ≤ 1`, and `0 < (x; q)_n` in a strictly ordered ring
when `x < 1`. In a linearly ordered commutative ring, the Weierstrass product inequality gives
`1 - (x; q)_n ≤ ∑_{i < n} x q ^ i`; in a linearly ordered field with `0 ≤ x ≤ 1` and `0 ≤ q < 1`
the geometric series turns this into the lower bound `1 - x / (1 - q) ≤ (x; q)_n`, uniform in
`n`. Nonnegativity holds for every `x ≤ 1` in a partially ordered commutative ring, positivity
holds for every `x < 1` in a partially strictly ordered commutative ring, and the Weierstrass
inequality holds for every `x ≤ 1` in a linearly ordered commutative ring; only the upper bound
`(x; q)_n ≤ 1` and the two lower bounds `(1 - x) ^ n ≤ (x; q)_n` and
`1 - x / (1 - q) ≤ (x; q)_n` need `0 ≤ x`.

With `qPochhammer_add`, in a linearly ordered field with `0 ≤ x ≤ 1`, `0 ≤ q < 1`, and `m ≤ n`,
these bounds control how far a partial product `(x; q)_m` is from a longer one
`(x; q)_n = (x; q)_m (x q ^ m; q)_{n - m}`: the second factor lies in
`[1 - x q ^ m / (1 - q), 1]`.
-/

public section

namespace TauCeti

open Finset

section OrderedRing

variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] {x q : R}

/-- For `x ≤ 1` and `0 ≤ q ≤ 1`, the q-Pochhammer product `(x; q)_n` is nonnegative; no lower
bound on `x` is needed. -/
theorem qPochhammer_nonneg (hx₁ : x ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (n : ℕ) :
    0 ≤ qPochhammer x q n := by
  rw [qPochhammer_def]
  refine prod_nonneg fun i _ ↦ sub_nonneg.2 ?_
  bound

/-- For `0 ≤ x ≤ 1` and `0 ≤ q ≤ 1`, the q-Pochhammer product `(x; q)_n` is at most one. -/
theorem qPochhammer_le_one (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (n : ℕ) :
    qPochhammer x q n ≤ 1 := by
  rw [qPochhammer_def]
  exact prod_le_one₀
    (fun i _ ↦ sub_nonneg.2 (by bound))
    fun i _ ↦ sub_le_self _ (mul_nonneg hx₀ (pow_nonneg hq₀ i))

/-- For `0 ≤ x ≤ 1` and `0 ≤ q ≤ 1`, every factor `1 - x q ^ i` of `(x; q)_n` is at least
`1 - x`, so `(1 - x) ^ n ≤ (x; q)_n`. -/
theorem one_sub_pow_le_qPochhammer (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (n : ℕ) : (1 - x) ^ n ≤ qPochhammer x q n := by
  calc (1 - x) ^ n = ∏ _i ∈ range n, (1 - x) := by simp
    _ ≤ qPochhammer x q n := by
      rw [qPochhammer_def]
      exact prod_le_prod₀ (fun _ _ ↦ sub_nonneg.2 hx₁)
        fun i _ ↦ sub_le_sub_left (mul_le_of_le_one_right hx₀ (pow_le_one₀ hq₀ hq₁)) 1

end OrderedRing

/-- For `x < 1` and `0 ≤ q ≤ 1` in a strictly ordered commutative ring, the q-Pochhammer
product `(x; q)_n` is positive; no lower bound on `x` is needed. -/
theorem qPochhammer_pos {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
    {x q : R} (hx₁ : x < 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (n : ℕ) :
    0 < qPochhammer x q n := by
  rw [qPochhammer_def]
  refine prod_pos fun i _ ↦ ?_
  rcases (pow_nonneg hq₀ i).eq_or_lt with hq | hq
  · rw [← hq, mul_zero, sub_zero]
    exact zero_lt_one
  · rw [← sub_add_sub_cancel 1 (q ^ i) (x * q ^ i), ← one_sub_mul]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.2 (pow_le_one₀ hq₀ hq₁))
      (mul_pos (sub_pos.2 hx₁) hq)

/-- **Weierstrass product inequality** for q-Pochhammer products: for every `x ≤ 1` and
`0 ≤ q ≤ 1`, `1 - (x; q)_n ≤ ∑_{i < n} x q ^ i`. -/
theorem one_sub_qPochhammer_le_sum {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {x q : R} (hx₁ : x ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (n : ℕ) :
    1 - qPochhammer x q n ≤ ∑ i ∈ range n, x * q ^ i := by
  rcases le_total 0 x with hx₀ | hx₀
  · have h := Multiset.one_sub_prod_map_one_sub_le_sum (s := (range n).val.map fun i ↦ x * q ^ i)
      (by simpa using fun i _ ↦ mul_nonneg hx₀ (pow_nonneg hq₀ i))
      (by simpa using fun i _ ↦ by bound)
    simpa [Multiset.map_map, Function.comp_def, qPochhammer_def, prod_eq_multiset_prod,
      sum_eq_multiset_sum] using h
  · have h := Finset.one_add_sum_le_prod (range n) (fun i ↦ -(x * q ^ i))
      fun i _ ↦ neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg hx₀ (pow_nonneg hq₀ i))
    simp only [sum_neg_distrib, ← sub_eq_add_neg] at h
    rw [← qPochhammer_def] at h
    exact sub_le_comm.1 h

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x q : K}

/-- For `0 ≤ x ≤ 1` and `0 ≤ q < 1`, the q-Pochhammer products are bounded below uniformly in
the length: `1 - x / (1 - q) ≤ (x; q)_n`. -/
theorem one_sub_div_le_qPochhammer (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (n : ℕ) : 1 - x / (1 - q) ≤ qPochhammer x q n := by
  have hgeom : ∑ i ∈ range n, q ^ i ≤ 1 / (1 - q) := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hq₀ hq₁
    rwa [pow_zero, ← range_eq_Ico] at h
  have h := one_sub_qPochhammer_le_sum hx₁ hq₀ hq₁.le n
  rw [← mul_sum] at h
  have := mul_le_mul_of_nonneg_left hgeom hx₀
  rw [mul_one_div] at this
  linarith

end OrderedField

end TauCeti
