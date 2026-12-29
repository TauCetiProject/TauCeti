/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Lower bounds for sums from finite subsets

A common lower bound on a set contained in the summation finset bounds the sum from
below by the lower bound times the set's cardinality, provided the remaining terms
are nonnegative.
-/

public section

namespace Finset

/-- A sum over a finset contains at least `Nat.card A` terms bounded below by `c` if
its terms on the subset `A` are bounded below by `c`. If the remaining terms are
nonnegative, the total is at least `Nat.card A • c`. -/
theorem natCard_nsmul_le_sum_of_subset {ι M : Type*} [AddCommMonoid M] [Preorder M]
    [IsOrderedAddMonoid M] {s : Finset ι} {A : Set ι} (hA : A ⊆ s)
    {c : M} {f : ι → M} (hc : ∀ x ∈ A, c ≤ f x)
    (hnonneg : ∀ x ∈ s, x ∉ A → 0 ≤ f x) : Nat.card A • c ≤ ∑ x ∈ s, f x := by
  classical
  let hfin := s.finite_toSet.subset hA
  have hsub : hfin.toFinset ⊆ s := fun x hx ↦ hA (hfin.mem_toFinset.mp hx)
  rw [Nat.card_eq_card_finite_toFinset hfin]
  exact (hfin.toFinset.card_nsmul_le_sum f c (fun x hx ↦ hc x (hfin.mem_toFinset.mp hx))).trans
    (sum_le_sum_of_subset_of_nonneg hsub fun x hx hxA ↦
      hnonneg x hx fun hx' ↦ hxA (hfin.mem_toFinset.mpr hx'))

end Finset
