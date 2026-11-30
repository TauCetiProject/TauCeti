/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp

/-!
# The `L¹` conditional expectation into an incomplete space

Mathlib's `L¹` conditional expectation `condExpL1` is defined through `setToFun`, which is `0`
when `L¹` is not complete. If the target `E` is not complete, then `L¹` is either trivial or
incomplete, since a nontrivial complete `L¹` forces `E` to be complete. In both cases
`condExpL1` is `0`.

## Main declarations

* `MeasureTheory.condExpL1_eq_zero_of_not_completeSpace`: into an incomplete space, `condExpL1`
  is `0`.
-/

public section

namespace MeasureTheory

/-- In an incomplete space the `L¹` conditional expectation `condExpL1` is `0`: either `L¹` is
trivial, or it is nontrivial and hence incomplete, in which case `condExpL1` is `0` by
definition. -/
theorem condExpL1_eq_zero_of_not_completeSpace {S E : Type*} {m m0 : MeasurableSpace S}
    {μ : Measure[m0] S} {hm : m ≤ m0} [SigmaFinite (μ.trim hm)] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : ¬CompleteSpace E) (f : S → E) : condExpL1 hm μ f = 0 := by
  rcases subsingleton_or_nontrivial (Lp E 1 μ) with hL | hL
  · exact Subsingleton.elim _ _
  have hL : ¬CompleteSpace (Lp E 1 μ) := fun _ => hE (completeSpace_of_completeSpace_Lp E 1 μ)
  simp only [condExpL1, setToFun, hL, ↓reduceDIte]

end MeasureTheory
