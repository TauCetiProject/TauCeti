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
`1 - x / (1 - q) ≤ (x; q)_n` need `0 ≤ x`. In a partially strictly ordered commutative ring,
`(x; q)_n` strictly decreases in `n` when `0 < x < 1` and `0 < q ≤ 1`.

With `qPochhammer_add`, in a linearly ordered field with `0 ≤ x ≤ 1`, `0 ≤ q < 1`, and `m ≤ n`,
these bounds control how far a partial product `(x; q)_m` is from a longer one
`(x; q)_n = (x; q)_m (x q ^ m; q)_{n - m}`: the second factor lies in
`[1 - x q ^ m / (1 - q), 1]`.

For products of factors `1 + x ^ n`, `TauCeti.prod_mul_prod_lt_prod_one_add_pow` states that in a
strictly ordered commutative semiring with `ExistsAddOfLE`, for `x > 1` and positive `p`, `k`,
`∏ j < k, (1 + (x * x) ^ j * x ^ (2 * p)) * ∏ j < 2 * p, (1 + (x * x) ^ j * x ^ k)` is less than
`∏ j < 2 * p + k, (1 + (x * x) ^ j)`. With `x * x = q` the right side is `(-1; q)_(2 * p + k)`.

## Provenance

`TauCeti.prod_mul_prod_lt_prod_one_add_pow` is adapted from
`New.SiegelWeil.prod_mul_prod_lt_prod_one_add_pow` in
`grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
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

/-- For `0 < x < 1` and `0 < q ≤ 1` in a strictly ordered commutative ring, the q-Pochhammer
product `(x; q)_n` strictly decreases in the length `n`. -/
theorem strictAnti_qPochhammer {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
    {x q : R} (hx₀ : 0 < x) (hx₁ : x < 1) (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    StrictAnti (qPochhammer x q) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [qPochhammer_succ]
  exact mul_lt_of_lt_one_right (qPochhammer_pos hx₁ hq₀.le hq₁ n)
    (sub_lt_self _ (mul_pos hx₀ (pow_pos hq₀ n)))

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

section StrictOrderedSemiring

/-- In a strictly ordered commutative semiring with `ExistsAddOfLE`, for `x > 1` and positive
`p`, `k`, the product of `∏ j < k, (1 + (x * x) ^ j * x ^ (2 * p))` and
`∏ j < 2 * p, (1 + (x * x) ^ j * x ^ k)` is less than `∏ j < 2 * p + k, (1 + (x * x) ^ j)`. -/
theorem prod_mul_prod_lt_prod_one_add_pow {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsStrictOrderedRing R] [ExistsAddOfLE R] {x : R} (hx : 1 < x) {p k : ℕ} (hp : 0 < p)
    (hk : 0 < k) :
    (∏ j ∈ range k, (1 + (x * x) ^ j * x ^ (2 * p))) *
        ∏ j ∈ range (2 * p), (1 + (x * x) ^ j * x ^ k) <
      ∏ j ∈ range (2 * p + k), (1 + (x * x) ^ j) := by
  -- The first product is the middle `k` factors of the right side. The outer factors are compared
  -- in pairs with equal exponent sums, by the rearrangement inequality for `1 < x ^ k` and
  -- `1 < x ^ (2 * p + k)`.
  have pair (j : ℕ) : (1 + (x * x) ^ j * x ^ k) * (1 + (x * x) ^ (p + j) * x ^ k) <
      (1 + (x * x) ^ j) * (1 + (x * x) ^ (p + k + j)) := by
    have h := mul_add_mul_lt_mul_add_mul (one_lt_pow₀ hx hk.ne')
      (one_lt_pow₀ hx (by omega : 2 * p + k ≠ 0))
    calc _ = (1 + x ^ (2 * (p + k + 2 * j))) + x ^ (2 * j) * (1 * x ^ (2 * p + k) + x ^ k * 1) := by
          ring
      _ < (1 + x ^ (2 * (p + k + 2 * j))) + x ^ (2 * j) * (1 * 1 + x ^ k * x ^ (2 * p + k)) := by
          gcongr
      _ = _ := by ring
  have middle (j : ℕ) : (x * x) ^ j * x ^ (2 * p) = (x * x) ^ (p + j) := by ring
  calc _ = (∏ j ∈ range k, (1 + (x * x) ^ (p + j))) *
          ∏ j ∈ range p, (1 + (x * x) ^ j * x ^ k) * (1 + (x * x) ^ (p + j) * x ^ k) := by
        simp only [middle]
        rw [two_mul, prod_range_add, prod_mul_distrib]
    _ < (∏ j ∈ range k, (1 + (x * x) ^ (p + j))) *
          ∏ j ∈ range p, (1 + (x * x) ^ j) * (1 + (x * x) ^ (p + k + j)) :=
        mul_lt_mul_of_pos_left (prod_lt_prod_of_nonempty₀ (fun j _ ↦ by positivity)
          (fun j _ ↦ pair j) (nonempty_range_iff.2 hp.ne')) (by positivity)
    _ = _ := by rw [show 2 * p + k = p + k + p by ring, prod_range_add, prod_range_add,
          prod_mul_distrib, mul_left_comm, mul_assoc]

end StrictOrderedSemiring

end TauCeti
