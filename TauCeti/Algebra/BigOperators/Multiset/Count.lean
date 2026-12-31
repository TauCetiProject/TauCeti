/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Sums of multiplicities over a multiset

For multisets `s` and `s'` with multiplicity functions `m` and `m'`, the sum
`∑_{a ∈ s} m'_a`, taken over the elements of `s` with repetition, is the inner product
`⟨m, m'⟩ = ∑_q m_q m'_q`. In particular `∑_{a ∈ s} m_a = ∑_q m_q²`, and the inequality
`2 ⟨m, m'⟩ ≤ ‖m‖² + ‖m'‖²` bounds the inner product by the squared norms.

## Main results

* `Multiset.sum_map_count_self`: `∑_{a ∈ s} m_a = ∑_q m_q²`.
* `Multiset.two_mul_sum_map_count_le`: `2 ∑_{a ∈ s} m'_a ≤ ∑_{a ∈ s} m_a + ∑_{a ∈ s'} m'_a`.
* `Multiset.count_map_product`: multiplicities after mapping a function over a multiset product.
* `Multiset.count_map_product_add`: the multiplicities of pairwise sums.
* `Multiset.count_map_product_sub`: the multiplicities of the differences `a - b`, for `a ∈ s` and
  `b ∈ t`; that of `0`, for `s = t`, is the sum of the squared multiplicities
  (`Multiset.count_zero_map_product_sub_self`).
-/

public section

namespace Multiset

section DecidableEq

variable {α : Type*} [DecidableEq α]

/-- The sum `∑_{a ∈ s} m_a` of the multiplicities over the elements of `s` is the sum of the
squared multiplicities `∑_q m_q²`. -/
theorem sum_map_count_self (s : Multiset α) :
    (s.map fun a => count a s).sum = ∑ q ∈ s.toFinset, count q s ^ 2 := by
  simp [Finset.sum_multiset_map_count, sq]

/-- `2 ⟨m, m'⟩ ≤ ‖m‖² + ‖m'‖²` for the multiplicity functions `m` and `m'` of `s` and `s'`:
`2 ∑_{a ∈ s} m'_a ≤ ∑_{a ∈ s} m_a + ∑_{a ∈ s'} m'_a`. -/
theorem two_mul_sum_map_count_le (s s' : Multiset α) :
    2 * (s.map fun a => count a s').sum ≤
      (s.map fun a => count a s).sum + (s'.map fun a => count a s').sum := by
  set T := s.toFinset ∪ s'.toFinset
  -- Write each sum over the common support `T`.
  have h (u : Multiset α) (hu : u.toFinset ⊆ T) (f : α → ℕ) :
      (u.map f).sum = ∑ q ∈ T, count q u * f q := by
    rw [Finset.sum_multiset_map_count, Finset.sum_subset hu fun q _ hq => by
      simp [count_eq_zero.mpr (by simpa using hq)]]
    simp
  rw [h s Finset.subset_union_left, h s Finset.subset_union_left,
    h s' Finset.subset_union_right, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  nlinarith [sq_nonneg ((count q s : ℤ) - count q s')]

/-- Each occurrence of `a` in `s` contributes the multiplicity of `g` among the values
`f (a, b)` for `b ∈ t` to the multiplicity of `g` in `(s ×ˢ t).map f`. -/
theorem count_map_product {β γ : Type*} (s : Multiset β) (t : Multiset γ)
    (f : β × γ → α) (g : α) :
    count g ((s ×ˢ t).map f) = (s.map fun a => count g (t.map fun b => f (a, b))).sum := by
  simp only [SProd.sprod, product, map_bind, map_map, Function.comp_def, count_bind]

/-- Each occurrence of `a` in `s` contributes the multiplicity of `-a + g` in `t`
to the multiplicity of `g` among the pairwise sums. -/
theorem count_map_product_add {G : Type*} [AddGroup G] [DecidableEq G] (s t : Multiset G) (g : G) :
    count g ((s ×ˢ t).map fun p => p.1 + p.2) = (s.map fun a => count (-a + g) t).sum := by
  have h (a : G) : count g (t.map (a + ·)) = count (-a + g) t := by
    simpa only [add_neg_cancel_left] using
      count_map_eq_count' (a + ·) t (add_right_injective a) (-a + g)
  simp only [count_map_product, h]

/-- The multiplicity of `g` among the differences `a - b`, for `a ∈ s` and `b ∈ t`: it is
`∑_{a ∈ s} m_{-g + a}`, for the multiplicity function `m` of `t`. -/
theorem count_map_product_sub {G : Type*} [AddGroup G] [DecidableEq G] (s t : Multiset G) (g : G) :
    count g ((s ×ˢ t).map fun p => p.1 - p.2) = (s.map fun a => count (-g + a) t).sum := by
  have h (a : G) : count g (t.map (a - ·)) = count (-g + a) t := by
    simpa [sub_eq_add_neg, neg_add_rev] using
      count_map_eq_count' (a - ·) t sub_right_injective (-g + a)
  simp only [count_map_product, h]

/-- The multiplicity of `0` among the differences of the elements of `s` is the sum
`∑_{a ∈ s} m_a = ∑_q m_q²` of the squared multiplicities. -/
theorem count_zero_map_product_sub_self {G : Type*} [AddGroup G] [DecidableEq G]
    (s : Multiset G) :
    count 0 ((s ×ˢ s).map fun p => p.1 - p.2) = (s.map fun a => count a s).sum := by
  simp [count_map_product_sub]

end DecidableEq

end Multiset
