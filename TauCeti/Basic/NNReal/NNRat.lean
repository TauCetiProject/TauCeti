/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.NNReal.Defs

/-!
# The cast of nonnegative rationals to nonnegative reals

The cast `ℚ≥0 → ℝ` factors through `ℝ≥0`. This is the version for `ℚ≥0` of Mathlib's
`NNReal.coe_natCast`.
-/

public section

open scoped NNReal

/-- The cast of a nonnegative rational to `ℝ` factors through `ℝ≥0`. -/
@[simp, norm_cast]
theorem NNReal.coe_nnratCast (q : ℚ≥0) : ((q : ℝ≥0) : ℝ) = q :=
  map_nnratCast NNReal.toRealHom q
