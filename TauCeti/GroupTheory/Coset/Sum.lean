/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import TauCeti.GroupTheory.QuotientGroup.Basic

/-!
# Sums over a finite group and over a subgroup

Let `A ≤ B` be finite subgroups of a group. The sum of a function over `B` is the sum over the left
cosets `b A` of the sums over these cosets (`Subgroup.sum_eq_sum_leftCosets`). If all of them are
equal, it is the relative index of `A` in `B` times the sum over `A`.

## Main result

* `Subgroup.sum_eq_relIndex_nsmul`: the sum over `B` as a multiple of the sum over `A`.
-/

public section

namespace Subgroup

attribute [local instance] Subgroup.fintypeOfFinite Subgroup.fintypeQuotientOfFiniteIndex

/-- Let `A ≤ B` be finite subgroups and let `F` have the same sum over `b A` as over `A` for every
`b` in `B`. Then its sum over `B` is the index of `A` times its sum over `A`. -/
theorem sum_eq_relIndex_nsmul {G M : Type*} [Group G] [AddCommMonoid M] {A B : Subgroup G}
    [Fintype A] [Fintype B] (hAB : A ≤ B) {F : G → M}
    (hF : ∀ b ∈ B, ∑ a : A, F (b * a) = ∑ a : A, F a) :
    ∑ b : B, F b = A.relIndex B • ∑ a : A, F a := by
  rw [relIndex, index, Nat.card_eq_fintype_card, ← Finset.card_univ,
    (A.subgroupOf B).sum_eq_sum_leftCosets fun b : B ↦ F b]
  refine Finset.sum_eq_card_nsmul fun q _ ↦ ?_
  rw [← hF q.out q.out.property]
  exact Fintype.sum_equiv (subgroupOfEquivOfLe hAB).toEquiv _ _ fun a ↦ by simp

end Subgroup
