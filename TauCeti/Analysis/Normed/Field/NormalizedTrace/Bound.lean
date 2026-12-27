/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.FieldTheory.NormalizedTrace

/-!
# Lower bound on normalized-trace norm bounds

The normalized trace fixes the scalar field. A constant bounding its norm, even just at the
unit of the extension field, must therefore be at least one.
-/

public section

namespace Algebra

/-- A norm bound for the normalized trace at `1` forces the bound constant to be at least one. -/
theorem one_le_of_norm_normalizedTrace_one_le (K L : Type*) [NormedField K] [NormedField L]
    [Algebra K L] [CharZero K] [Algebra.IsIntegral K L] {C : ℝ}
    (h : ‖normalizedTrace K L (1 : L)‖ ≤ C * ‖(1 : L)‖) : 1 ≤ C := by
  have htrace : normalizedTrace K L (1 : L) = 1 := by
    simpa only [map_one] using normalizedTrace_algebraMap_apply_eq_self K L (1 : K)
  simpa only [htrace, norm_one, mul_one] using h

end Algebra
