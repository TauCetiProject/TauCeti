/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-!
# Reducing bounds by an `Lᵖ` seminorm to functions in `Lᵖ`

An inequality `a ≤ C ‖g‖_{Lᵖ}` with `C ≠ 0` is trivial when the right-hand side is infinite. For
`p ≠ 0` it therefore suffices to prove it under the assumption `g ∈ Lᵖ`
(`MeasureTheory.le_mul_eLpNorm_of_memLp_imp`). This removes integrability hypotheses from norm
estimates whose proof needs them.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- For `p ≠ 0` and a nonzero constant `C`, a bound `a ≤ C ‖g‖_{Lᵖ}` only has to be shown for
`g ∈ Lᵖ`, since otherwise the right-hand side is infinite. -/
theorem le_mul_eLpNorm_of_memLp_imp {α E : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [TopologicalSpace E] [ENorm E] {g : α → E} {p a C : ℝ≥0∞} (hp : p ≠ 0) (hC : C ≠ 0)
    (h : MemLp g p μ → a ≤ C * eLpNorm g p μ) : a ≤ C * eLpNorm g p μ := by
  by_cases hg : eLpNorm g p μ = ∞
  · simp [hg, hC]
  · exact h ((memLp_iff_eLpNorm_of_ne_zero hp).2 (lt_top_iff_ne_top.2 hg))

end MeasureTheory
