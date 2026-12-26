/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The slowly varying cutoff takes values in `[0, 1]`

The slowly varying cutoff `TauCeti.slowCutoff R` of the gluing at an end is a rescaled and shifted
smooth transition. This file records that it takes values in `[0, 1]`
(`TauCeti.slowCutoff_nonneg`, `TauCeti.slowCutoff_le_one`), so that its derivative vanishes
wherever it takes one of the values `0` and `1`, also at the ends of the interval on which it varies
(`TauCeti.deriv_slowCutoff_eq_zero_of_eq_zero`, `TauCeti.deriv_slowCutoff_eq_zero_of_eq_one`).
-/

public section

namespace TauCeti

/-- The slowly varying cutoff is nonnegative. -/
theorem slowCutoff_nonneg (R s : ℝ) : 0 ≤ slowCutoff R s := by
  rw [slowCutoff_apply]
  exact neckCutoff_nonneg _ _

/-- The slowly varying cutoff is at most `1`. -/
theorem slowCutoff_le_one (R s : ℝ) : slowCutoff R s ≤ 1 := by
  rw [slowCutoff_apply]
  exact neckCutoff_le_one _ _

/-- The slowly varying cutoff is stationary where it is `0`, its minimum. -/
theorem deriv_slowCutoff_eq_zero_of_eq_zero {R s : ℝ} (h : slowCutoff R s = 0) :
    deriv (slowCutoff R) s = 0 :=
  IsLocalMin.deriv_eq_zero (.of_forall fun t ↦ h ▸ slowCutoff_nonneg R t)

/-- The slowly varying cutoff is stationary where it is `1`, its maximum. -/
theorem deriv_slowCutoff_eq_zero_of_eq_one {R s : ℝ} (h : slowCutoff R s = 1) :
    deriv (slowCutoff R) s = 0 :=
  IsLocalMax.deriv_eq_zero (.of_forall fun t ↦ h ▸ slowCutoff_le_one R t)

end TauCeti
