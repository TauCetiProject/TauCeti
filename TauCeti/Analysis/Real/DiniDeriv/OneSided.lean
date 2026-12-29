/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Real.DiniDeriv

/-!
# Points where the one-sided derivatives differ

For an arbitrary function `f : ℝ → ℝ`, the points at which both one-sided derivatives of `f` exist,
finite or infinite, and differ form a countable set. This is a corollary of Young's countability
theorems `countable_setOf_upperRightDini_lt_lowerLeftDini` and
`countable_setOf_upperLeftDini_lt_lowerRightDini`.

## Main results

- `countable_setOf_rightDini_ne_leftDini`: the points where both right Dini derivatives agree, both
  left Dini derivatives agree, and the two common values in `EReal` differ form a countable set.
- `countable_setOf_tendsto_slope_ne`: the same for the one-sided limits in `EReal` of the slope,
  which may be `⊤` or `⊥`.
- `countable_setOf_hasDerivWithinAt_Ioi_ne_Iio`: the points where `f` has finite one-sided
  derivatives that differ form a countable set.

## References

- E. Hewitt and K. Stromberg, *Real and Abstract Analysis*, Springer-Verlag, 1965,
  §17, (17.9), p. 262.
- B. S. Thomson, *Real Functions*, Lecture Notes in Mathematics 1170, Springer, 1985,
  §59, p. 143.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.Real

/-- The points where both right Dini derivatives of `f` equal some `a : EReal`, both left Dini
derivatives equal some `b : EReal`, and `a ≠ b`, form a countable set (Hewitt–Stromberg, (17.9)). -/
theorem countable_setOf_rightDini_ne_leftDini (f : ℝ → ℝ) :
    {x | ∃ a b : EReal, a ≠ b ∧ upperRightDini f x = a ∧ lowerRightDini f x = a ∧
      upperLeftDini f x = b ∧ lowerLeftDini f x = b}.Countable := by
  refine ((countable_setOf_upperRightDini_lt_lowerLeftDini f).union
    (countable_setOf_upperLeftDini_lt_lowerRightDini f)).mono ?_
  rintro x ⟨a, b, hab, hRu, hRl, hLu, hLl⟩
  rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, hRu, hRl, hLu, hLl]
  exact hab.lt_or_gt

/-- The points where the slope of `f` has a limit `a` in `EReal` from the right and a limit `b`
from the left, with `a ≠ b`, form a countable set; the limits may be `⊤` or `⊥`
(Hewitt–Stromberg, (17.9)). -/
theorem countable_setOf_tendsto_slope_ne (f : ℝ → ℝ) :
    {x | ∃ a b : EReal, a ≠ b ∧ Tendsto (fun y ↦ (slope f x y : EReal)) (𝓝[>] x) (𝓝 a) ∧
      Tendsto (fun y ↦ (slope f x y : EReal)) (𝓝[<] x) (𝓝 b)}.Countable := by
  refine (countable_setOf_rightDini_ne_leftDini f).mono ?_
  rintro x ⟨a, b, hab, hR, hL⟩
  refine ⟨a, b, hab, ?_, ?_, ?_, ?_⟩
  · rw [upperRightDini_def, hR.limsup_eq]
  · rw [lowerRightDini_def, hR.liminf_eq]
  · rw [upperLeftDini_def, hL.limsup_eq]
  · rw [lowerLeftDini_def, hL.liminf_eq]

/-- The points where `f` has a finite right derivative and a finite left derivative that differ
form a countable set. -/
theorem countable_setOf_hasDerivWithinAt_Ioi_ne_Iio (f : ℝ → ℝ) :
    {x | ∃ a b : ℝ, a ≠ b ∧ HasDerivWithinAt f a (Ioi x) x ∧
      HasDerivWithinAt f b (Iio x) x}.Countable := by
  refine (countable_setOf_rightDini_ne_leftDini f).mono ?_
  rintro x ⟨a, b, hab, hR, hL⟩
  rw [hasDerivWithinAt_Ioi_iff_dini] at hR
  rw [hasDerivWithinAt_Iio_iff_dini] at hL
  exact ⟨a, b, EReal.coe_injective.ne hab, hR.1, hR.2, hL.1, hL.2⟩

end TauCeti.Real
