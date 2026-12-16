/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The weighted variance decomposition

For weights `w i` summing to `1` and the weighted mean `m = ∑ i, w i * b i`, the weighted mean
square deviation of the points `b i` from any `a` is the squared deviation of `a` from `m` plus
the weighted mean square deviation from `m`:

`∑ i, w i * (a - b i) ^ 2 = (a - m) ^ 2 + ∑ i, w i * (m - b i) ^ 2`.

With nonnegative real weights, the first term is the only one that depends on `a`, so the weighted
mean is the unique minimizer of `a ↦ ∑ i, w i * (a - b i) ^ 2`; over a strictly ordered ring,
with distinct points `b i`, the weighted variance vanishes exactly when the weights are carried by
a single point. Applied pointwise to quantile
functions, the identity describes quadratic Wasserstein barycenters on the real line.

The same weights also express the defect of a quadratic form from the weighted average of its
diagonal through second differences: for any family `B i j` in a module over the ring `R` of
weights,

`∑ i, ∑ j, (w i * w j) • (B i i - B i j - B j i + B j j)`
`  = (2 : R) • (∑ i, w i • B i i - ∑ i, ∑ j, (w i * w j) • B i j)`.

For `B i j = b i * b j` in `R` it says that `∑ i, ∑ j, w i * w j * (b i - b j) ^ 2` is twice the
weighted variance `∑ i, w i * b i ^ 2 - m ^ 2`.

## Main results

* `Finset.sum_mul_sub_sq_eq`: the weighted variance decomposition.
* `Finset.eq_one_and_sum_mul_eq_of_sum_eq_one`: weights summing to one and carried by one point
  give that point weight one, and their weighted sum evaluates at that point.
* `Finset.sum_mul_sub_sq_eq_zero_iff`: with nonnegative weights and distinct points, the weighted
  variance vanishes exactly when the weights are carried by a single point.
* `Finset.sum_sum_mul_smul_sub_sub_add_eq`: the second-difference form of the defect of a
  quadratic form from the average of its diagonal.
-/

public section

namespace Finset

/-- **The weighted variance decomposition.** If the weights `w i` sum to `1` over `s`, then for
every `a` the weighted sum `∑ i ∈ s, w i * (a - b i) ^ 2` equals
`(a - m) ^ 2 + ∑ i ∈ s, w i * (m - b i) ^ 2`, where `m = ∑ i ∈ s, w i * b i` is the weighted mean
of the `b i`. -/
theorem sum_mul_sub_sq_eq {ι R : Type*} [CommRing R] (s : Finset ι) {w : ι → R}
    (hw : ∑ i ∈ s, w i = 1) (a : R) (b : ι → R) :
    ∑ i ∈ s, w i * (a - b i) ^ 2 =
      (a - ∑ i ∈ s, w i * b i) ^ 2 + ∑ i ∈ s, w i * (∑ j ∈ s, w j * b j - b i) ^ 2 := by
  -- Expand both weighted sums into the three sums `∑ w i`, `∑ w i * b i` and `∑ w i * b i ^ 2`.
  have hexpand (c : R) : ∑ i ∈ s, w i * (c - b i) ^ 2 =
      c ^ 2 * ∑ i ∈ s, w i - 2 * c * ∑ i ∈ s, w i * b i + ∑ i ∈ s, w i * b i ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hexpand, hexpand, hw]
  ring

/-- If weights sum to `1` over `s` and vanish away from `i ∈ s`, then `w i = 1` and the weighted
sum of any family `b` is `b i`. -/
theorem eq_one_and_sum_mul_eq_of_sum_eq_one {ι R : Type*} [NonAssocSemiring R]
    (s : Finset ι) {w : ι → R} (hw : ∑ j ∈ s, w j = 1) {i : ι} (hi : i ∈ s)
    (hother : ∀ j ∈ s, j ≠ i → w j = 0) (b : ι → R) :
    w i = 1 ∧ ∑ j ∈ s, w j * b j = b i := by
  have hwi : w i = 1 := by
    rw [← hw, sum_eq_single_of_mem i hi hother]
  refine ⟨hwi, ?_⟩
  rw [sum_eq_single_of_mem i hi fun j hj hji ↦ by rw [hother j hj hji, zero_mul], hwi, one_mul]

/-- **Zero weighted variance.** For nonnegative weights `w i` summing to `1` over `s` in a
strictly ordered ring and points `b i` that are distinct on `s`, the weighted variance
`∑ i ∈ s, w i * (m - b i) ^ 2` about the weighted mean `m = ∑ i ∈ s, w i * b i` vanishes exactly
when the weights are carried by a single point of `s`. -/
theorem sum_mul_sub_sq_eq_zero_iff {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {s : Finset ι} {w b : ι → R} (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw : ∑ i ∈ s, w i = 1) (hb : Set.InjOn b s) :
    ∑ i ∈ s, w i * (∑ j ∈ s, w j * b j - b i) ^ 2 = 0 ↔
      ∃ i ∈ s, ∀ j ∈ s, j ≠ i → w j = 0 := by
  rw [sum_eq_zero_iff_of_nonneg fun i hi ↦ mul_nonneg (hw0 i hi) (sq_nonneg _)]
  constructor
  · intro h
    -- A point carrying positive weight sits at the mean.
    have hmean (i : ι) (hi : i ∈ s) (hwi : w i ≠ 0) : b i = ∑ j ∈ s, w j * b j :=
      (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        ((mul_eq_zero.1 (h i hi)).resolve_left hwi))).symm
    obtain ⟨i, hi, hwi⟩ := exists_ne_zero_of_sum_ne_zero (hw.symm ▸ one_ne_zero)
    exact ⟨i, hi, fun j hj hji ↦ by_contra fun hwj ↦
      hji (hb hj hi ((hmean j hj hwj).trans (hmean i hi hwi).symm))⟩
  · rintro ⟨i, hi, hother⟩ j hj
    -- With a single point carrying weight, that weight is `1` and the mean is that point.
    obtain ⟨hwi, hsum⟩ := eq_one_and_sum_mul_eq_of_sum_eq_one s hw hi hother b
    rcases eq_or_ne j i with rfl | hji
    · rw [hsum, hwi, one_mul, sub_self, zero_pow two_ne_zero]
    · rw [hother j hj hji, zero_mul]

/-- **Second differences of a weighted quadratic form.** If the weights `w i` sum to `1` over `s`,
then for every family `B i j` in an `R`-module the weighted sum of the second differences
`B i i - B i j - B j i + B j j` is twice the defect
`∑ i, w i • B i i - ∑ i, ∑ j, (w i * w j) • B i j` of the quadratic form from the weighted average
of its diagonal. -/
theorem sum_sum_mul_smul_sub_sub_add_eq {ι R M : Type*} [CommSemiring R] [AddCommGroup M]
    [Module R M] (s : Finset ι) {w : ι → R} (hw : ∑ i ∈ s, w i = 1) (B : ι → ι → M) :
    ∑ i ∈ s, ∑ j ∈ s, (w i * w j) • (B i i - B i j - B j i + B j j) =
      (2 : R) • (∑ i ∈ s, w i • B i i - ∑ i ∈ s, ∑ j ∈ s, (w i * w j) • B i j) := by
  -- The two diagonal terms are each the weighted average of the diagonal.
  have h₁ : ∑ i ∈ s, ∑ j ∈ s, (w i * w j) • B i i = ∑ i ∈ s, w i • B i i :=
    sum_congr rfl fun i _ ↦ by rw [← sum_smul, ← mul_sum, hw, mul_one]
  have h₂ : ∑ i ∈ s, ∑ j ∈ s, (w i * w j) • B j j = ∑ i ∈ s, w i • B i i := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ by rw [← sum_smul, ← sum_mul, hw, one_mul]
  -- The two off-diagonal terms agree after exchanging the order of summation.
  have h₃ : ∑ i ∈ s, ∑ j ∈ s, (w i * w j) • B j i = ∑ i ∈ s, ∑ j ∈ s, (w i * w j) • B i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [mul_comm]
  simp only [smul_add, smul_sub, sum_add_distrib, sum_sub_distrib, h₁, h₂, h₃, two_smul]
  abel

end Finset
