/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Quotients and differences of finite products and sums agreeing outside a finset

If two functions `a` and `b` into a commutative group agree on the symmetric difference of two
finsets `s` and `t`, then `(∏ i ∈ t, b i) / (∏ i ∈ t, a i) = ∏ i ∈ s, (b i / a i)`
(`Finset.prod_div_prod_eq_prod_div`). Additively, in an additive commutative group,
`(∑ i ∈ t, b i) - (∑ i ∈ t, a i) = ∑ i ∈ s, (b i - a i)` (`Finset.sum_sub_sum_eq_sum_sub`).
-/

public section

namespace Finset

/-- If `a` and `b` agree on `s \ t` and on `t \ s`, then the quotient of their products over `t`
equals the product of pointwise quotients over `s`. -/
@[to_additive /-- If `a` and `b` agree on `s \ t` and on `t \ s`, then the difference of their sums
over `t` equals the sum of pointwise differences over `s`. -/]
theorem prod_div_prod_eq_prod_div {ι G : Type*} [CommGroup G] {a b : ι → G}
    (s : Finset ι) {t : Finset ι}
    (hs : ∀ i ∈ s, i ∉ t → a i = b i) (ht : ∀ i ∈ t, i ∉ s → a i = b i) :
    (∏ i ∈ t, b i) / (∏ i ∈ t, a i) = ∏ i ∈ s, (b i / a i) := by
  rw [← prod_div_distrib]
  exact prod_congr_of_eq_on_inter
    (fun i hi his ↦ by rw [ht i hi his, div_self'])
    (fun i hi hit ↦ by rw [hs i hi hit, div_self'])
    fun _ _ _ ↦ rfl

end Finset
