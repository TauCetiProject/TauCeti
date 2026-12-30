/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal

/-!
# The numbers `2 - 2 cos (π j / n)`

The numbers `2 - 2 cos (π j / n)`, `j = 0, …, n - 1`, are the eigenvalues of the second difference
matrix on `n` sites with free ends. This file proves that they increase strictly with `j ≤ n`
(`Real.strictMonoOn_two_sub_two_mul_cos`), so that they are distinct.
-/

public section

namespace Real

/-- The numbers `2 - 2 cos (π j / n)` are strictly increasing in `j ≤ n`, since the
Chebyshev nodes `cos (j π / n)` are strictly decreasing. -/
theorem strictMonoOn_two_sub_two_mul_cos (n : ℕ) :
    StrictMonoOn (fun j : ℕ ↦ 2 - 2 * cos (π * j / n)) (Set.Iic n) := by
  intro a _ b hb hab
  have h := Polynomial.Chebyshev.node_lt (Set.mem_Iic.1 hb) hab
  simp only [Polynomial.Chebyshev.node, mul_comm _ π] at h
  linarith

end Real
