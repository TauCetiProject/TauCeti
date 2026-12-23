/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.NNReal.Basic

/-!
# The natural floor of a nonnegative real

A nonnegative real has the same natural floor whether it is read in `ℝ≥0` or in `ℝ`. This compares
step functions `t ↦ s ⌊c t⌋` of a time in `ℝ≥0` and of a real time.
-/

public section

open scoped NNReal

/-- The natural floor of a nonnegative real does not change when it is read in `ℝ`. -/
@[simp, norm_cast] theorem NNReal.natFloor_coe (x : ℝ≥0) : ⌊(x : ℝ)⌋₊ = ⌊x⌋₊ :=
  Nat.map_floor NNReal.toRealHom (fun _ _ h ↦ NNReal.coe_lt_coe.2 h) x
