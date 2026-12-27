/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Group.Int.Defs

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import TauCeti.Algebra.Group.Periods

/-!
# Functions on integer vectors which are periodic in every coordinate

A function on `ι →₀ ℤ` that does not change when a coordinate is lowered by one is constant, since
its periods (`Function.periods`) contain the generators `Finsupp.single i 1`.

## Main results

* `Finsupp.eq_apply_zero_of_sub_single`: such a function takes the value `g 0` everywhere.
-/

public section

namespace Finsupp

/-- A function on `ι →₀ ℤ` that does not change when a coordinate is lowered by one is constant. -/
theorem eq_apply_zero_of_sub_single {ι α : Type*} (g : (ι →₀ ℤ) → α)
    (h : ∀ (c : ι →₀ ℤ) (i : ι), g (c - single i 1) = g c) (c : ι →₀ ℤ) : g c = g 0 := by
  have hc : c ∈ Function.periods g := by
    rw [← sum_single c]
    refine AddSubmonoidClass.finsuppSum_mem _ _ _ fun i _ ↦ ?_
    rw [← smul_single_one]
    refine zsmul_mem (Function.mem_periods.mpr fun a ↦ ?_) _
    rw [← h (a + single i 1) i, add_sub_cancel_right]
  simpa using Function.mem_periods.mp hc 0

end Finsupp
