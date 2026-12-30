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

For real `y` and `r`, the kernel `phiKernel y r = exp (-y r) - 1 + y r` is the second-order
Taylor remainder of the exponential. This file records its defining equation, its vanishing on
both coordinate axes, its convexity in `y` on `(0, ∞)`, and the quadratic upper bound for
`|phiKernel y r|` when `|y r| ≤ 1`.
-/
public section
noncomputable section
open Set
open scoped Topology
namespace TauCeti
/-- The Laplace kernel `exp (-y r) - 1 + y r`. -/
def phiKernel (y r : ℝ) : ℝ := Real.exp ((-y) * r) - 1 + y * r
/-- The defining equation of the Laplace kernel. -/
theorem phiKernel_def (y r : ℝ) : phiKernel y r = Real.exp ((-y) * r) - 1 + y * r := (rfl)
/-- The Laplace kernel vanishes when its second argument is zero. -/
@[simp]
theorem phiKernel_zero_right (y : ℝ) : phiKernel y 0 = 0 := by
  simp [phiKernel]
/-- The Laplace kernel vanishes when its first argument is zero. -/
@[simp]
theorem phiKernel_zero_left (r : ℝ) : phiKernel 0 r = 0 := by
  simp [phiKernel]
/-- Quadratic bound for the second-order exponential remainder `exp (-y r) - 1 + y r`. -/
theorem abs_exp_neg_mul_sub_one_add_le {y r : ℝ} (h : |(-y) * r| ≤ 1) :
    |Real.exp ((-y) * r) - 1 + y * r| ≤ y ^ 2 * r ^ 2 := by
  have h' := Real.abs_exp_sub_one_sub_id_le h
  have heq : Real.exp ((-y) * r) - 1 + y * r = Real.exp ((-y) * r) - 1 - (-y) * r := by ring
  rw [heq]
  exact h'.trans_eq (by ring)
/-- The Laplace kernel is convex in its first argument on positive reals. -/
theorem convexOn_phiKernel (r : ℝ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun z : ℝ => phiKernel z r) := by
  refine ⟨convex_Ioi 0, fun z _ w _ a b ha hb hab => ?_⟩
  have harg : -(a * z + b * w) * r = a * ((-z) * r) + b * ((-w) * r) := by ring
  have hlin : (a * z + b * w) * r = a * (z * r) + b * (w * r) := by ring
  simp only [phiKernel, smul_eq_mul, harg]
  have hexp := convexOn_exp.2 (Set.mem_univ ((-z) * r)) (Set.mem_univ ((-w) * r)) ha hb hab
  simp only [smul_eq_mul] at hexp
  have h' : a * (Real.exp ((-z) * r) - 1 + z * r) + b * (Real.exp ((-w) * r) - 1 + w * r) -
      (Real.exp (a * ((-z) * r) + b * ((-w) * r)) - 1 + (a * z + b * w) * r)
      = (a * Real.exp ((-z) * r) + b * Real.exp ((-w) * r) -
          Real.exp (a * ((-z) * r) + b * ((-w) * r))) + (1 - a - b) := by
    rw [hlin]; ring
  nlinarith [hexp, h', hab]
end TauCeti
