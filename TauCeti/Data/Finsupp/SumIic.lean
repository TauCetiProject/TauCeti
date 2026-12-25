/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finset.Finsupp
public import Mathlib.Data.Finsupp.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sums of products over a box of finitely supported functions

A product of finite sums `∏_i ∑_{a ∈ t i} f i a` expands into a sum over the choices of one index
`a` for each `i`. Mathlib's `Finset.prod_sum` indexes the choices by dependent functions on the
finite index set. This file indexes them by finitely supported functions, which is the form needed
when the choices are exponent vectors, such as those of the divisors of an element of a unique
factorization monoid.

## Main results

* `Finset.prod_sum_eq_sum_finsupp`: the expansion over `Finset.finsupp`.
* `Finsupp.sum_Iic_prod`: `∑_{t ≤ s} ∏_i c i (t i) = ∏_i ∑_{a ≤ s i} c i a` when `c i 0 = 1`.
-/

public section

variable {ι α R : Type*} [CommSemiring R]

/-- A product over `i ∈ s` of sums over `t i` is the sum, over the finitely supported functions `g`
on `s` with `g i ∈ t i`, of the products over `s`. -/
theorem Finset.prod_sum_eq_sum_finsupp [Zero α] (s : Finset ι) (t : ι → Finset α)
    (f : ι → α → R) :
    ∏ i ∈ s, ∑ a ∈ t i, f i a = ∑ g ∈ s.finsupp t, ∏ i ∈ s, f i (g i) := by
  classical
  rw [prod_sum, Finset.finsupp, sum_map]
  refine sum_congr (by congr!) fun g _ ↦ ?_
  rw [← prod_attach s fun i ↦ f i _]
  exact prod_congr rfl fun i _ ↦ by simp [Finsupp.indicator_of_mem i.property]

/-- **Sums of products over the functions below `s`.** If `c i 0 = 1` for all `i`, the sum over the
finitely supported functions `t ≤ s` of the products `∏_i c i (t i)` is `∏_i ∑_{a ≤ s i} c i a`. -/
theorem Finsupp.sum_Iic_prod [AddCommMonoid α] [PartialOrder α] [IsBotZeroClass α]
    [OrderBot α] [LocallyFiniteOrder α] [DecidableEq ι] [DecidableEq α] (s : ι →₀ α)
    {c : ι → α → R} (hc : ∀ i, c i 0 = 1) :
    ∑ t ∈ Finset.Iic s, t.prod c = s.prod fun i a ↦ ∑ b ∈ Finset.Iic a, c i b := by
  have hbox : Finset.Iic s = s.support.finsupp fun i ↦ Finset.Iic (s i) := by
    ext t
    simp only [Finset.mem_Iic, Finset.mem_finsupp_iff]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i _ ↦ h i⟩, fun h i ↦ ?_⟩
    · simp only [Finsupp.mem_support_iff]
      exact mt fun hi ↦ le_antisymm (hi ▸ h i) zero_le
    by_cases hi : i ∈ s.support
    · exact h.2 i hi
    · rw [Finsupp.notMem_support_iff.mp fun hit ↦ hi (h.1 hit)]
      exact zero_le
  rw [Finsupp.prod, Finset.prod_sum_eq_sum_finsupp, hbox]
  exact Finset.sum_congr rfl fun t ht ↦
    Finsupp.prod_of_support_subset _ (Finset.mem_finsupp_iff.mp ht).1 _ fun i _ ↦ hc i
