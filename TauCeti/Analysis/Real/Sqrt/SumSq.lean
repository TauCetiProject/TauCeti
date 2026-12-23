/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Scaling a square root of a sum of squares

`Real.sqrt_sq_add_sum_smul` factors a common dilation out of the Euclidean length.
-/

public section

/-- Scaling all coordinates, including a leading unit coordinate, scales length by `|r|`. -/
theorem Real.sqrt_sq_add_sum_smul {ι : Type*} [Fintype ι] (r : ℝ) (y : ι → ℝ) :
    √(r ^ 2 + ∑ i, (r • y) i ^ 2) = |r| * √(1 + ∑ i, y i ^ 2) := by
  rw [← Real.sqrt_sq_mul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, mul_add, mul_one]
