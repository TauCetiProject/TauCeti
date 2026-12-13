/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Filter

/-!
# The zero set of an updated function

Updating a function `f` at `i` to a nonzero value removes `i` from its set of zeros, and leaves
the other zeros unchanged (`Finset.filter_update_eq_zero`). This is the finset form, for the zeros
in a finset `s`, of Mathlib's `Function.support_update_of_ne_zero`.
-/

public section

namespace Finset

variable {ι M : Type*} [DecidableEq ι] [Zero M] [DecidableEq M]

/-- Updating a function `f` at `i` to a nonzero value removes `i` from its zeros in `s`. -/
theorem filter_update_eq_zero (s : Finset ι) (f : ι → M) (i : ι) {a : M} (ha : a ≠ 0) :
    {j ∈ s | Function.update f i a j = 0} = {j ∈ s | f j = 0}.erase i := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [ha]
  · simp [hj]

end Finset
