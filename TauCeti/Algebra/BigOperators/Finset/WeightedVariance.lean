/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The weighted variance decomposition

For weights `w i` summing to `1` and the weighted mean `m = ∑ i, w i * b i`, the weighted mean
square deviation of the points `b i` from any `a` is the squared deviation of `a` from `m` plus
the weighted mean square deviation from `m`:

`∑ i, w i * (a - b i) ^ 2 = (a - m) ^ 2 + ∑ i, w i * (m - b i) ^ 2`.

With nonnegative real weights, the first term is the only one that depends on `a`, so the weighted
mean is the unique minimizer of `a ↦ ∑ i, w i * (a - b i) ^ 2`. Applied pointwise to quantile
functions, the identity describes quadratic Wasserstein barycenters on the real line.

The same weights also express the defect of a quadratic form from the weighted average of its
diagonal through second differences: for any family `B i j` in a module over the ring `R` of
weights,

`∑ i, ∑ j, (w i * w j) • (B i i - B i j - B j i + B j j)`
`  = (2 : R) • (∑ i, w i • B i i - ∑ i, ∑ j, (w i * w j) • B i j)`.

For `B i j = b i * b j` in `R` it says that `∑ i, ∑ j, w i * w j * (b i - b j) ^ 2` is twice the
weighted variance `∑ i, w i * b i ^ 2 - m ^ 2`.

## Main results

* `TauCeti.weighted_cross_pair` and `TauCeti.weighted_diagonal_pair`: scalar factorizations
  shared by the aggregate identities and weighted comparison proofs.

* `Finset.sum_sum_mul_add_cross_eq_two_mul_sum_mul_sum` and
  `Finset.sum_sum_mul_add_diagonal_eq_two_mul_sum_mul_sum`: the two subtraction-free weighted
  pairings, without normalization of the weights.

* `Finset.sum_mul_sub_sq_eq`: the weighted variance decomposition.
* `Finset.sum_sum_mul_smul_sub_sub_add_eq`: the second-difference form of the defect of a
  quadratic form from the average of its diagonal.
-/

public section

namespace TauCeti

/-- Factor the common pair of weights from the two crossed products. -/
theorem weighted_cross_pair {R : Type*} [CommSemiring R] (u v a b c d : R) :
    (u * a) * (v * d) + (v * b) * (u * c) = u * v * (a * d + b * c) := by
  ring

/-- Factor the common pair of weights from the two diagonal products. -/
theorem weighted_diagonal_pair {R : Type*} [CommSemiring R] (u v a b c d : R) :
    u * (v * b * d) + v * (u * a * c) = u * v * (a * c + b * d) := by
  ring

end TauCeti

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

/-- The weighted sum of the two cross products is twice the product of weighted sums. -/
theorem sum_sum_mul_add_cross_eq_two_mul_sum_mul_sum {ι R : Type*} [CommSemiring R]
    (s : Finset ι) (w a b : ι → R) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i * b j + a j * b i)) =
      2 * ((∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * b i)) := by
  simp_rw [← TauCeti.weighted_cross_pair, sum_add_distrib]
  have hswap : (∑ i ∈ s, ∑ j ∈ s, (w j * a j) * (w i * b i)) =
      ∑ i ∈ s, ∑ j ∈ s, (w i * a i) * (w j * b j) := sum_comm
  rw [hswap]
  simp_rw [← mul_sum, ← sum_mul]
  rw [two_mul]

/-- The weighted sum of two diagonal products is twice the total weight times their moment. -/
theorem sum_sum_mul_add_diagonal_eq_two_mul_sum_mul_sum {ι R : Type*} [CommSemiring R]
    (s : Finset ι) (w a b : ι → R) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * (a i * b i + a j * b j)) =
      2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * a i * b i)) := by
  simp_rw [← TauCeti.weighted_diagonal_pair, sum_add_distrib]
  have hswap : (∑ i ∈ s, ∑ j ∈ s, w j * (w i * a i * b i)) =
      ∑ i ∈ s, ∑ j ∈ s, w i * (w j * a j * b j) := sum_comm
  rw [hswap]
  simp_rw [← mul_sum, ← sum_mul]
  rw [two_mul]

end Finset
