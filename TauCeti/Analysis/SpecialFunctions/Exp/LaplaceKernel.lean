/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-!
# The Laplace remainder kernel

For real `y` and `r`, the kernel `laplaceKernel y r = exp (-y r) - 1 + y r` is the second-order
Taylor remainder of the exponential. This file records its defining equation, its vanishing on
both coordinate axes, its nonnegativity, its monotonicity in `y` on `[0, ∞)`, the linear bound
on `y r ≥ 0`, and the quadratic upper bound for `|laplaceKernel y r|` when `|y r| ≤ 1`.
-/
public section
noncomputable section
open Set
open scoped Topology
namespace TauCeti
/-- The Laplace kernel `exp (-y r) - 1 + y r`. -/
def laplaceKernel (y r : ℝ) : ℝ := Real.exp ((-y) * r) - 1 + y * r
/-- The defining equation of the Laplace kernel. -/
theorem laplaceKernel_def (y r : ℝ) :
    laplaceKernel y r = Real.exp ((-y) * r) - 1 + y * r := (rfl)
/-- The Laplace kernel vanishes when its second argument is zero. -/
@[simp]
theorem laplaceKernel_zero_right (y : ℝ) : laplaceKernel y 0 = 0 := by
  simp [laplaceKernel]
/-- The Laplace kernel vanishes when its first argument is zero. -/
@[simp]
theorem laplaceKernel_zero_left (r : ℝ) : laplaceKernel 0 r = 0 := by
  simp [laplaceKernel]
/-- The Laplace kernel is nonnegative. -/
theorem laplaceKernel_nonneg (y r : ℝ) : 0 ≤ laplaceKernel y r := by
  rw [laplaceKernel_def]
  linarith [Real.add_one_le_exp ((-y) * r)]
/-- For `0 ≤ y r`, the Laplace kernel is bounded above by `y r`. -/
theorem laplaceKernel_le_mul {y r : ℝ} (h : 0 ≤ y * r) : laplaceKernel y r ≤ y * r := by
  rw [laplaceKernel_def]
  have hexp : Real.exp ((-y) * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith
/-- Quadratic bound for the second-order exponential remainder `exp (-y r) - 1 + y r`. -/
theorem abs_laplaceKernel_le {y r : ℝ} (h : |y * r| ≤ 1) :
    |laplaceKernel y r| ≤ y ^ 2 * r ^ 2 := by
  have h1 : |(-y) * r| ≤ 1 := by simpa only [abs_mul, abs_neg] using h
  have h' := Real.abs_exp_sub_one_sub_id_le h1
  have heq : Real.exp ((-y) * r) - 1 + y * r = Real.exp ((-y) * r) - 1 - (-y) * r := by ring
  rw [laplaceKernel_def, heq]
  exact h'.trans_eq (by ring)
/-- The Laplace kernel is continuous in its second argument. -/
@[fun_prop]
theorem continuous_laplaceKernel (y : ℝ) : Continuous (fun r : ℝ => laplaceKernel y r) := by
  have h : (fun r : ℝ => laplaceKernel y r) =
      fun r : ℝ => Real.exp ((-y) * r) - 1 + y * r := by
    funext r; exact laplaceKernel_def y r
  rw [h]; fun_prop
/-- The Laplace kernel is monotone in its first argument on `[0, ∞)`. -/
theorem monotoneOn_laplaceKernel (r : ℝ) :
    MonotoneOn (fun y : ℝ => laplaceKernel y r) (Set.Ici (0 : ℝ)) := by
  intro y hy z _ hyz
  change laplaceKernel y r ≤ laplaceKernel z r
  rw [laplaceKernel_def, laplaceKernel_def]
  have hexp : Real.exp ((-z) * r) = Real.exp ((-y) * r) * Real.exp ((-(z - y)) * r) := by
    rw [← Real.exp_add]; congr 1; ring
  have hineq : 1 + (-(z - y)) * r ≤ Real.exp ((-(z - y)) * r) := by
    simpa only [add_comm] using Real.add_one_le_exp ((-(z - y)) * r)
  have hstep : Real.exp ((-y) * r) * (1 + (-(z - y)) * r) ≤ Real.exp ((-z) * r) := by
    rw [hexp]; exact mul_le_mul_of_nonneg_left hineq (le_of_lt (Real.exp_pos _))
  have hy0 : 0 ≤ y := hy
  have hzy : 0 ≤ z - y := by linarith
  have hsign : 0 ≤ (z - y) * r * (1 - Real.exp ((-y) * r)) := by
    rcases le_total 0 r with hr | hr
    · have hprod : -y * r ≤ 0 := by nlinarith [mul_nonneg hy0 hr]
      have hle : Real.exp ((-y) * r) ≤ 1 := Real.exp_le_one_iff.mpr hprod
      exact mul_nonneg (mul_nonneg hzy hr) (by linarith)
    · have hprod : 0 ≤ -y * r := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hy0 hr]
      have hge : 1 ≤ Real.exp ((-y) * r) := Real.one_le_exp hprod
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hzy hr)
        (by linarith)
  have hdiff : Real.exp ((-z) * r) - Real.exp ((-y) * r) + (z - y) * r =
      (Real.exp ((-z) * r) - Real.exp ((-y) * r) * (1 + (-(z - y)) * r)) +
        (z - y) * r * (1 - Real.exp ((-y) * r)) := by ring
  have hnonneg : 0 ≤ Real.exp ((-z) * r) -
      Real.exp ((-y) * r) * (1 + (-(z - y)) * r) := by linarith
  linarith [hdiff, hnonneg, hsign]
end TauCeti
