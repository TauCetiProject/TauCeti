/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# A principal power against the Cauchy kernel

For `s ≠ 0` and `s ≠ x`, the product of the power `s ^ a` and the Cauchy kernel `1 / (s - x)` is
`s ^ (a - 1)` times the factor `1 + x / (s - x) = s / (s - x)`
(`Complex.cpow_div_sub_eq_one_add_mul_cpow_sub_one`). The factor is bounded on every set of `s` at
positive distance from `x`, so there the kernel improves the decay of the power by one order.
-/

public section

namespace Complex

/-- One factor `s` split off a principal power against the Cauchy kernel: for `s ≠ 0` and `s ≠ x`,
`s ^ a / (s - x) = (1 + x / (s - x)) * s ^ (a - 1)`. -/
theorem cpow_div_sub_eq_one_add_mul_cpow_sub_one (a : ℂ) {s x : ℂ} (hs : s ≠ 0) (hsx : s ≠ x) :
    s ^ a / (s - x) = (1 + x / (s - x)) * s ^ (a - 1) := by
  have hsx' : s - x ≠ 0 := sub_ne_zero.2 hsx
  rw [cpow_sub _ _ hs, cpow_one]
  field_simp
  ring

end Complex
