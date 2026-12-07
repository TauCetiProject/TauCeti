/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Sums of functions supported on class representatives

Let `s` be a setoid on `α` and `w` a function on its classes. The function on `α` equal to
`w q` at the chosen representative `q.out` of each class `q` and to `0` elsewhere has, over any
set contained in the class `c` and containing `c.out`, the sum `w c`. This is the standard way
to realise prescribed class sums by a function on `α`.

## Main results

* `TauCeti.finsum_mem_ite_eq_out_eq`: the sum over such a set is `w c`.
-/

public section

namespace TauCeti

/-- The function equal to `w q` at the representative `q.out` of each class `q` of a setoid and to
`0` elsewhere sums to `w c` over any set contained in the class `c` and containing `c.out`. -/
theorem finsum_mem_ite_eq_out_eq {α M : Type*} [AddCommMonoid M] {s : Setoid α}
    [DecidableEq α] (w : Quotient s → M) {c : Quotient s} {S : Set α}
    (hS : ∀ j ∈ S, Quotient.mk s j = c) (hc : c.out ∈ S) :
    ∑ᶠ j ∈ S, (if j = (Quotient.mk s j).out then w (Quotient.mk s j) else 0) = w c := by
  rw [finsum_mem_def, finsum_eq_single _ c.out fun j hne ↦ Set.indicator_apply_eq_zero.mpr
    fun hj ↦ by rw [hS j hj, ite_eq_right hne], Set.indicator_of_mem hc]
  simp only [Quotient.out_eq, ite_true]

end TauCeti
