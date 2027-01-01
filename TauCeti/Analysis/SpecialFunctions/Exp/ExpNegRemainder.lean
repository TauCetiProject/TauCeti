/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
/-!
# The second-order exponential remainder
For real `y, r`, `expNegRemainder y r = exp (-y r) - 1 + y r`. We record its defining equation,
nonnegativity, one-sided linear bound, quadratic bound on `|y r| ≤ 1`, symmetry, scaling identity
`expNegRemainder (B * y) (r / B) = expNegRemainder y r` for `B ≠ 0`, joint continuity and
monotonicity in `y` on `[0, ∞)`. For an offspring law of mean one and `0 < u < 1`, the integral of
`expNegRemainder (-log (1 - u)) (k - 1)` under the law is the generating-function defect
`f (1 - u) - (1 - u)` divided by `1 - u`, where `f` is the offspring generating function. -/
public section
noncomputable section
open Set
open scoped Topology
namespace TauCeti
/-- The second-order exponential remainder `exp (-y r) - 1 + y r`. -/
def expNegRemainder (y r : ℝ) : ℝ := Real.exp ((-y) * r) - 1 + y * r
/-- The defining equation of the exponential remainder. -/
theorem expNegRemainder_def (y r : ℝ) :
    expNegRemainder y r = Real.exp ((-y) * r) - 1 + y * r := (rfl)
/-- The exponential remainder vanishes when its second argument is zero. -/
@[simp]
theorem expNegRemainder_zero_right (y : ℝ) : expNegRemainder y 0 = 0 := by simp [expNegRemainder]
/-- The exponential remainder vanishes when its first argument is zero. -/
@[simp]
theorem expNegRemainder_zero_left (r : ℝ) : expNegRemainder 0 r = 0 := by simp [expNegRemainder]
/-- The exponential remainder is nonnegative. -/
theorem expNegRemainder_nonneg (y r : ℝ) : 0 ≤ expNegRemainder y r := by
  rw [expNegRemainder_def]; linarith [Real.add_one_le_exp ((-y) * r)]
/-- For `0 ≤ y r`, the exponential remainder is bounded above by `y r`. -/
theorem expNegRemainder_le_mul {y r : ℝ} (h : 0 ≤ y * r) : expNegRemainder y r ≤ y * r := by
  rw [expNegRemainder_def]
  have hexp : Real.exp ((-y) * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith); linarith
/-- If `|y r| ≤ 1`, then `|expNegRemainder y r| ≤ y² r²` for the second-order exponential
remainder `expNegRemainder y r = exp (-y r) - 1 + y r`. -/
theorem abs_expNegRemainder_le {y r : ℝ} (h : |y * r| ≤ 1) :
    |expNegRemainder y r| ≤ y ^ 2 * r ^ 2 := by
  have h1 : |(-y) * r| ≤ 1 := by simpa only [abs_mul, abs_neg] using h
  have h' := Real.abs_exp_sub_one_sub_id_le h1
  have heq : Real.exp ((-y) * r) - 1 + y * r = Real.exp ((-y) * r) - 1 - (-y) * r := by ring
  rw [expNegRemainder_def, heq]; exact h'.trans_eq (by ring)
/-- The exponential remainder is symmetric in its two arguments. -/
theorem expNegRemainder_comm (y r : ℝ) : expNegRemainder y r = expNegRemainder r y := by
  simp only [expNegRemainder_def]; rw [show (-y) * r = (-r) * y by ring]
  ring
/-- Multiplying `y` by a nonzero `B` and dividing `r` by `B` leaves the remainder unchanged. -/
theorem expNegRemainder_mul_div (y r B : ℝ) (hB : B ≠ 0) :
    expNegRemainder (B * y) (r / B) = expNegRemainder y r := by
  simp only [expNegRemainder_def]; congr 1 <;> field_simp [hB]
/-- The exponential remainder is continuous jointly in its two arguments. -/
@[fun_prop]
theorem _root_.Continuous.expNegRemainder {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf :
    Continuous f) (hg : Continuous g) : Continuous (fun x => expNegRemainder (f x) (g x)) := by
  simp_rw [expNegRemainder_def]
  fun_prop
/-- The exponential remainder is monotone in its first argument on `[0, ∞)`. -/
theorem monotoneOn_expNegRemainder_left (r : ℝ) :
    MonotoneOn (fun y : ℝ => expNegRemainder y r) (Set.Ici (0 : ℝ)) := by
  intro y hy z _ hyz
  change expNegRemainder y r ≤ expNegRemainder z r; rw [expNegRemainder_def, expNegRemainder_def]
  have hexp : Real.exp ((-z) * r) = Real.exp ((-y) * r) * Real.exp ((-(z - y)) * r) := by
    rw [← Real.exp_add]; congr 1; ring
  have hineq : 1 + (-(z - y)) * r ≤ Real.exp ((-(z - y)) * r) := by
    simpa only [add_comm] using Real.add_one_le_exp ((-(z - y)) * r)
  have hstep : Real.exp ((-y) * r) * (1 + (-(z - y)) * r) ≤ Real.exp ((-z) * r) := by
    rw [hexp]; exact mul_le_mul_of_nonneg_left hineq (le_of_lt (Real.exp_pos _))
  have hy0 : 0 ≤ y := hy; have hzy : 0 ≤ z - y := by linarith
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
  have hnonneg : 0 ≤ Real.exp ((-z) * r) - Real.exp ((-y) * r) * (1 + (-(z - y)) * r) := by linarith
  linarith [hdiff, hnonneg, hsign]
end TauCeti
