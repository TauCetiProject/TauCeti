/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Order.BigOperators.Ring.Multiset

/-!
# Bounds for q-Pochhammer products with parameters in `[0, 1]`

For `0 ≤ x ≤ 1` and `0 ≤ q ≤ 1` in a linearly ordered commutative ring, every factor
`1 - x q ^ i` of the finite q-Pochhammer product `(x; q)_n = ∏_{i < n} (1 - x q ^ i)` lies in
`[1 - x, 1]`. Hence `(1 - x) ^ n ≤ (x; q)_n ≤ 1`, and `0 < (x; q)_n` when `x < 1`. The
Weierstrass product inequality gives `1 - (x; q)_n ≤ ∑_{i < n} x q ^ i`; in a field with `q < 1`
the geometric series turns this into the lower bound `1 - x / (1 - q) ≤ (x; q)_n`, uniform in `n`.

With `qPochhammer_add`, these bounds control how far a partial product `(x; q)_m` is from a longer
one `(x; q)_n = (x; q)_m (x q ^ m; q)_{n - m}`: the second factor lies in
`[1 - x q ^ m / (1 - q), 1]`.
-/

public section

namespace TauCeti

open Finset

section OrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {x q : R}

private theorem mul_pow_le_one (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (i : ℕ) :
    x * q ^ i ≤ 1 :=
  (mul_le_of_le_one_right hx₀ (pow_le_one₀ hq₀ hq₁)).trans hx₁

/-- For `0 ≤ x ≤ 1` and `0 ≤ q ≤ 1`, the q-Pochhammer product `(x; q)_n` is nonnegative. -/
theorem qPochhammer_nonneg (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (n : ℕ) :
    0 ≤ qPochhammer x q n := by
  rw [qPochhammer_def]
  exact prod_nonneg fun i _ ↦ sub_nonneg.2 (mul_pow_le_one hx₀ hx₁ hq₀ hq₁ i)

/-- For `0 ≤ x < 1` and `0 ≤ q ≤ 1`, the q-Pochhammer product `(x; q)_n` is positive. -/
theorem qPochhammer_pos (hx₀ : 0 ≤ x) (hx₁ : x < 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (n : ℕ) :
    0 < qPochhammer x q n := by
  rw [qPochhammer_def]
  exact prod_pos fun i _ ↦
    sub_pos.2 ((mul_le_of_le_one_right hx₀ (pow_le_one₀ hq₀ hq₁)).trans_lt hx₁)

/-- For `0 ≤ x ≤ 1` and `0 ≤ q ≤ 1`, the q-Pochhammer product `(x; q)_n` is at most one. -/
theorem qPochhammer_le_one (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (n : ℕ) :
    qPochhammer x q n ≤ 1 := by
  rw [qPochhammer_def]
  exact prod_le_one₀
    (fun i _ ↦ sub_nonneg.2 (mul_pow_le_one hx₀ hx₁ hq₀ hq₁ i))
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

/-- **Weierstrass product inequality** for q-Pochhammer products: for `0 ≤ x ≤ 1` and
`0 ≤ q ≤ 1`, `1 - (x; q)_n ≤ ∑_{i < n} x q ^ i`. -/
theorem one_sub_qPochhammer_le_sum (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (n : ℕ) : 1 - qPochhammer x q n ≤ ∑ i ∈ range n, x * q ^ i := by
  have h := Multiset.one_sub_prod_map_one_sub_le_sum (s := (range n).val.map fun i ↦ x * q ^ i)
    (by simpa using fun i _ ↦ mul_nonneg hx₀ (pow_nonneg hq₀ i))
    (by simpa using fun i _ ↦ mul_pow_le_one hx₀ hx₁ hq₀ hq₁ i)
  simpa [Multiset.map_map, Function.comp_def, qPochhammer_def, prod_eq_multiset_prod,
    sum_eq_multiset_sum] using h

end OrderedRing

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x q : K}

/-- For `0 ≤ x ≤ 1` and `0 ≤ q < 1`, the q-Pochhammer products are bounded below uniformly in
the length: `1 - x / (1 - q) ≤ (x; q)_n`. -/
theorem one_sub_div_le_qPochhammer (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (n : ℕ) : 1 - x / (1 - q) ≤ qPochhammer x q n := by
  have hgeom : ∑ i ∈ range n, q ^ i ≤ 1 / (1 - q) := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hq₀ hq₁
    rwa [pow_zero, ← range_eq_Ico] at h
  have h := one_sub_qPochhammer_le_sum hx₀ hx₁ hq₀ hq₁.le n
  rw [← mul_sum] at h
  have := mul_le_mul_of_nonneg_left hgeom hx₀
  rw [mul_one_div] at this
  linarith

end OrderedField

end TauCeti
