/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Nat.Choose.Sum

/-!
# Power sums of a scaled or translated family

Let `a` be a family of elements of a commutative ring, indexed by a finset `s`. If the power sums
`∑ c ∈ s, a c ^ t` vanish for `t < n`, then the binomial expansion of `(a c - b) ^ n` shows that
the `n`-th power sum does not change under a translation by `b`.

## Main statements

* `Finset.sum_smul_pow`: over a commutative semiring, scaling a family by `c` multiplies its
  `k`-th power sum by `c ^ k`.
* `Finset.sum_sub_pow_eq_sum_pow_of_sum_pow_eq_zero`: if `∑ c ∈ s, a c ^ t = 0` for `t < n`, then
  `∑ c ∈ s, (a c - b) ^ n = ∑ c ∈ s, a c ^ n`.
-/

public section

namespace Finset

/-- Scaling a family by a constant scales its sum of powers by the same power of the constant. -/
theorem sum_smul_pow {ι R : Type*} [CommSemiring R] (s : Finset ι) (c : R)
    (v : ι → R) (k : ℕ) :
    ∑ i ∈ s, (c • v) i ^ k = c ^ k * ∑ i ∈ s, v i ^ k := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- If the power sums `∑ c ∈ s, a c ^ t` vanish for `t < n`, then
`∑ c ∈ s, (a c - b) ^ n = ∑ c ∈ s, a c ^ n` for every `b`. -/
theorem sum_sub_pow_eq_sum_pow_of_sum_pow_eq_zero {R ι : Type*} [CommRing R] (s : Finset ι)
    {a : ι → R} {n : ℕ} (h : ∀ t < n, ∑ c ∈ s, a c ^ t = 0) (b : R) :
    ∑ c ∈ s, (a c - b) ^ n = ∑ c ∈ s, a c ^ n := by
  simp_rw [sub_eq_add_neg, add_pow]
  rw [sum_comm, sum_range_succ, sum_eq_zero, zero_add]
  · simp
  · intro m hm
    rw [← sum_mul, ← sum_mul, h m (mem_range.1 hm), zero_mul, zero_mul]

end Finset
