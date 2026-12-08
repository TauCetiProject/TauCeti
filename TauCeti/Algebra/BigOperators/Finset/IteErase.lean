/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Products with one factor replaced by one

Replacing the factor at `a` by `1` in a product over a finite set `s` gives the product over
`s.erase a`, and replacing the term at `a` by `0` in a sum gives the sum over `s.erase a`. Neither
needs `a ∈ s`. Combined with `Finset.sum_erase_eq_sub`, a sum over the indices `i ≠ a` of a finite
type is the full sum minus the term at `a`.

## Main results

* `Finset.prod_ite_eq_prod_erase`, `Finset.sum_ite_eq_sum_erase`.
-/

public section

namespace Finset

variable {ι M : Type*} [CommMonoid M] [DecidableEq ι]

/-- Replacing the factor at `a` by `1` in a product over `s` gives the product over `s.erase a`. -/
@[to_additive /-- Replacing the term at `a` by `0` in a sum over `s` gives the sum over
`s.erase a`. -/]
theorem prod_ite_eq_prod_erase (s : Finset ι) (a : ι) (f : ι → M) :
    (∏ i ∈ s, if i = a then 1 else f i) = ∏ i ∈ s.erase a, f i := by
  rw [← filter_ne', prod_filter]
  simp only [ne_eq, ite_not]

end Finset
