/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Cancellation in alternating sums over subsets

The signed sum `∑_{t ⊆ s} (-1)^{|t|} f t` over the subsets of a finite set `s` vanishes if the
summand does not depend on whether a fixed element of `s` belongs to `t`. Mathlib's
`Finset.sum_powerset_neg_one_pow_card_of_nonempty` is the case of a constant summand.

## Main results

* `Finset.sum_powerset_neg_one_pow_card_smul_eq_zero`: the cancellation, for summands in an
  additive commutative group.
-/

public section

namespace Finset

/-- If `f t` does not depend on whether the element `a ∈ s` belongs to `t`, then the signed sum
`∑_{t ⊆ s} (-1)^{|t|} f t` vanishes: adding `a` to `t` changes the sign and not the value. -/
theorem sum_powerset_neg_one_pow_card_smul_eq_zero {α M : Type*} [AddCommGroup M] [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∈ s) (f : Finset α → M)
    (hf : ∀ t ⊆ s, a ∉ t → f (insert a t) = f t) :
    ∑ t ∈ s.powerset, (-1 : ℤ) ^ #t • f t = 0 := by
  rw [← insert_erase ha, sum_powerset_insert (notMem_erase a s), ← sum_add_distrib]
  refine sum_eq_zero fun t ht ↦ ?_
  have hts := mem_powerset.1 ht
  have hat : a ∉ t := fun h ↦ notMem_erase a s (hts h)
  rw [card_insert_of_notMem hat, hf t (hts.trans (erase_subset a s)) hat, pow_succ, mul_neg_one,
    neg_zsmul, add_neg_cancel]

end Finset
