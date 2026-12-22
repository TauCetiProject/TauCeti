/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Lattice

/-!
# Differences of weighted sums and total variation

For two weight vectors `p, q` on a nonempty finite type with the same total, the difference of the
weighted sums of a function `f` is at most the largest mass difference `sup_s (p(s) - q(s))` over
the subsets `s`, times the oscillation `sup f - inf f`:
`∑ i, (p i - q i) * f i ≤ c * D` (`TauCeti.sum_sub_mul_le_mul`), and the same bound holds for the
absolute value (`TauCeti.abs_sum_sub_mul_le_mul`). For probability vectors this is the estimate
`|∫ f dp - ∫ f dq| ≤ ‖p - q‖_TV osc f` of the total variation distance. It follows by replacing
`f` by `f - min f`, which does not change the sum, and keeping only the terms with `p i > q i`.
-/

public section

open Finset

namespace TauCeti

variable {ι R : Type*} [Fintype ι] [Nonempty ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Total variation bound.** If `p` and `q` have the same total, every subset carries at most
`c` more `p`-mass than `q`-mass, and the values of `f` differ by at most `D`, then
`∑ i, (p i - q i) * f i ≤ c * D`. -/
theorem sum_sub_mul_le_mul {p q f : ι → R} {c D : R} (hpq : ∑ i, p i = ∑ i, q i)
    (hc : ∀ s : Finset ι, ∑ i ∈ s, p i - ∑ i ∈ s, q i ≤ c) (hD : ∀ i j, f i - f j ≤ D) :
    ∑ i, (p i - q i) * f i ≤ c * D := by
  obtain ⟨m, hm⟩ := Finite.exists_min f
  set s := univ.filter fun i ↦ q i < p i
  have hD0 : 0 ≤ D := by simpa using hD m m
  -- Subtracting the constant `f m` does not change the sum.
  have hshift : ∑ i, (p i - q i) * f i = ∑ i, (p i - q i) * (f i - f m) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hpq, sub_self, zero_mul, sub_zero]
  calc ∑ i, (p i - q i) * f i = ∑ i, (p i - q i) * (f i - f m) := hshift
    _ ≤ ∑ i ∈ s, (p i - q i) * (f i - f m) := by
      rw [← sum_filter_add_sum_filter_not univ fun i ↦ q i < p i]
      refine add_le_of_nonpos_right (sum_nonpos fun i hi ↦ ?_)
      simp only [mem_filter, mem_univ, true_and, not_lt] at hi
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hi) (sub_nonneg.2 (hm i))
    _ ≤ ∑ i ∈ s, (p i - q i) * D := by
      refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hD i m) ?_
      simp only [s, mem_filter, mem_univ, true_and] at hi
      exact (sub_pos.2 hi).le
    _ = (∑ i ∈ s, p i - ∑ i ∈ s, q i) * D := by rw [← sum_sub_distrib, sum_mul]
    _ ≤ c * D := mul_le_mul_of_nonneg_right (hc s) hD0

/-- **Total variation bound, absolute value.** If `p` and `q` have the same total, the masses of
every subset differ by at most `c`, and the values of `f` differ by at most `D`, then
`|∑ i, (p i - q i) * f i| ≤ c * D`. -/
theorem abs_sum_sub_mul_le_mul {p q f : ι → R} {c D : R} (hpq : ∑ i, p i = ∑ i, q i)
    (hc : ∀ s : Finset ι, |∑ i ∈ s, p i - ∑ i ∈ s, q i| ≤ c) (hD : ∀ i j, f i - f j ≤ D) :
    |∑ i, (p i - q i) * f i| ≤ c * D := by
  refine abs_le.2 ⟨?_, sum_sub_mul_le_mul hpq (fun s ↦ (le_abs_self _).trans (hc s)) hD⟩
  have hc' (s : Finset ι) : ∑ i ∈ s, q i - ∑ i ∈ s, p i ≤ c := by
    have := neg_le_abs (∑ i ∈ s, p i - ∑ i ∈ s, q i)
    rw [neg_sub] at this
    exact this.trans (hc s)
  have h := sum_sub_mul_le_mul hpq.symm hc' hD
  have hneg : ∑ i, (p i - q i) * f i = -∑ i, (q i - p i) * f i := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [← neg_mul, neg_sub]
  rw [hneg]
  exact neg_le_neg h

end TauCeti
