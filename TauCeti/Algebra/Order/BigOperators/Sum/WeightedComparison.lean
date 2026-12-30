/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.LinearCombination

/-!
# A sum over a finite set and a weighted sum over a larger one

Let `T ⊆ S` be finite sets, and let `W` be weights on `S` which are at most `c` on `T` and have the
total mass `c #T` that the constant weight `c` has on `T`. For a nonnegative function `s`, the sums
`c ∑_T s` and `∑_S W s` then differ only through the mass of `W` outside `T`, which is also the mass
that `W` misses on `T`. `Finset.abs_mul_sum_sub_sum_mul_le` bounds the difference by the sum of
`W U` over `S \ T`, for any `U` that dominates there both `s` and an upper bound of `s` on `T`.
-/

public section

/-- Let `W ≥ 0` be weights on a finite set `S` of total mass `c #T`, where `T ⊆ S` and `W ≤ c` on
`T`. Let `s ≥ 0` on `S`, let `s ≤ B` on `T`, and let `U ≥ B` and `U ≥ s` on `S \ T`. Then `c ∑_T s`
differs from `∑_S W s` by at most the sum of `W U` over `S \ T`. -/
theorem Finset.abs_mul_sum_sub_sum_mul_le {ι R : Type*} [DecidableEq ι] [CommRing R] [LinearOrder R]
    [IsOrderedRing R] {S T : Finset ι} (hTS : T ⊆ S) {W s U : ι → R} {B c : R}
    (hW0 : ∀ i ∈ S, 0 ≤ W i) (hWc : ∀ i ∈ T, W i ≤ c) (hW : ∑ i ∈ S, W i = c * T.card)
    (hs : ∀ i ∈ S, 0 ≤ s i) (hB : ∀ i ∈ T, s i ≤ B) (hBU : ∀ i ∈ S \ T, B ≤ U i)
    (hU : ∀ i ∈ S \ T, s i ≤ U i) :
    |c * ∑ i ∈ T, s i - ∑ i ∈ S, W i * s i| ≤ ∑ i ∈ S \ T, W i * U i := by
  have hW0' : ∀ i ∈ S \ T, 0 ≤ W i := fun i hi ↦ hW0 i (mem_sdiff.1 hi).1
  -- The mass that `W` misses on `T` is its mass outside `T`.
  have hmass : ∑ i ∈ T, (c - W i) * B = ∑ i ∈ S \ T, W i * B := by
    rw [← sum_sdiff hTS] at hW
    rw [← sum_mul, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]
    linear_combination -B * hW
  have hsplit : c * ∑ i ∈ T, s i - ∑ i ∈ S, W i * s i =
      ∑ i ∈ T, (c - W i) * s i - ∑ i ∈ S \ T, W i * s i := by
    simp only [← sum_sdiff hTS, sub_mul, sum_sub_distrib, mul_sum]
    ring
  rw [hsplit]
  refine abs_sub_le_of_nonneg_of_le
    (sum_nonneg fun i hi ↦ mul_nonneg (sub_nonneg.2 (hWc i hi)) (hs i (hTS hi))) ?_
    (sum_nonneg fun i hi ↦ mul_nonneg (hW0' i hi) (hs i (mem_sdiff.1 hi).1))
    (sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hU i hi) (hW0' i hi))
  calc ∑ i ∈ T, (c - W i) * s i ≤ ∑ i ∈ T, (c - W i) * B :=
        sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hB i hi) (sub_nonneg.2 (hWc i hi))
    _ = ∑ i ∈ S \ T, W i * B := hmass
    _ ≤ ∑ i ∈ S \ T, W i * U i :=
        sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hBU i hi) (hW0' i hi)
