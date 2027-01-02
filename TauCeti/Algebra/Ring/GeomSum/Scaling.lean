/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Commute.Defs

/-!
# Scaling homogeneous sums of powers

A sum `∑ c i * z ^ e i * y ^ (N - e i)` with all exponents `e i ≤ N` is homogeneous of degree `N` in
`(z, y)`. At `z = x * y`, for commuting `x` and `y`, it is therefore the product of
`∑ c i * x ^ e i` and `y ^ N`. The case of all coefficients equal to `1` and exponents
`0, 1, …, n - 1` expresses the two-variable geometric sum of `x * y` and `y` by the geometric sum
of `x`.

## Main results

* `Commute.sum_mul_mul_pow_mul_pow_sub`: the identity for arbitrary coefficients and exponents, in
  any semiring.
* `Commute.geom_sum₂_eq_geom_sum_mul_pow`: the identity for geometric sums, in any semiring.
-/

public section

open Finset

namespace Commute

variable {R : Type*} [Semiring R] {x y : R}

/-- Scaling a homogeneous sum of degree `N`: if `x` and `y` commute and `e i ≤ N` for all `i ∈ s`,
then `∑_{i ∈ s} c i (x y) ^ e i y ^ (N - e i) = (∑_{i ∈ s} c i x ^ e i) y ^ N`. -/
theorem sum_mul_mul_pow_mul_pow_sub {ι : Type*} (h : Commute x y) {s : Finset ι} (c : ι → R)
    {e : ι → ℕ} {N : ℕ} (he : ∀ i ∈ s, e i ≤ N) :
    ∑ i ∈ s, c i * (x * y) ^ e i * y ^ (N - e i) = (∑ i ∈ s, c i * x ^ e i) * y ^ N := by
  rw [sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [h.mul_pow, mul_assoc, mul_assoc, pow_mul_pow_sub y (he i hi), mul_assoc]

/-- Scaling a geometric sum: if `x` and `y` commute, then
`∑_{i < n} (x y) ^ i y ^ (n - 1 - i) = (∑_{i < n} x ^ i) y ^ (n - 1)`. -/
theorem geom_sum₂_eq_geom_sum_mul_pow (h : Commute x y) (n : ℕ) :
    ∑ i ∈ range n, (x * y) ^ i * y ^ (n - 1 - i) = (∑ i ∈ range n, x ^ i) * y ^ (n - 1) := by
  simpa using h.sum_mul_mul_pow_mul_pow_sub (s := range n) 1 (e := id) (N := n - 1)
    fun i hi ↦ Nat.le_sub_one_of_lt (mem_range.1 hi)

end Commute
