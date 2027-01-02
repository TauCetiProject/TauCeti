/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import TauCeti.Data.Finsupp.Multiset

/-!
# Exponent vectors with entries at most one

The sum of unit steps `∑ i ∈ s, single i 1` of a finite set `s` is the exponent vector of the
squarefree monomial `∏ i ∈ s, X i`. Its entries are `0` and `1`
(`Finsupp.finsetSum_single_one_apply`), and it determines `s`
(`Finsupp.sum_single_one_injective`). Conversely, every exponent vector with entries at most `1` is
of this form, for its support.

## Main results

* `Finsupp.sum_support_single_one_eq_iff`: an exponent vector is the sum of the unit steps at the
  elements of its support if and only if its entries are at most `1`.
-/

public section

namespace Finsupp

variable {σ : Type*}

/-- A monomial is the squarefree monomial of the set of its variables if and only if all its
exponents are at most `1`. -/
theorem sum_support_single_one_eq_iff {u : σ →₀ ℕ} :
    ∑ i ∈ u.support, single i 1 = u ↔ ∀ i, u i ≤ 1 := by
  classical
  simp only [Finsupp.ext_iff, finsetSum_single_one_apply, mem_support_iff]
  refine forall_congr' fun i ↦ ?_
  split_ifs <;> omega

end Finsupp
