/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.LinearCombination

/-!
# Exponential scaling of sums of squares

`Real.sum_exp_smul_sq_mul_exp` cancels one factor of the squared dilation.
-/

public section

/-- A sum of squares scaled by `exp (-s)` in each coordinate retains one factor of
`exp (-s)` after multiplication by `exp s`. -/
theorem Real.sum_exp_smul_sq_mul_exp {ι : Type*} [Fintype ι] (s : ℝ) (v : ι → ℝ) :
    (∑ i, (Real.exp (-s) • v) i ^ 2) * Real.exp s = (∑ i, v i ^ 2) * Real.exp (-s) := by
  have h : Real.exp (-s) * Real.exp s = 1 := by
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos s).ne']
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  linear_combination (∑ i, v i ^ 2) * Real.exp (-s) * h
