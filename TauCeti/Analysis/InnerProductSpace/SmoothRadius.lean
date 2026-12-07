/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# A smooth approximation to distance from a point

On a real inner product space the radius `√(ε² + ‖x - a‖²)` is smooth for nonzero `ε`.
Its Fréchet derivative has operator norm strictly less than one. The smoothness, derivative and
bounds specialize the regularized-distance API `TauCeti.contDiff_sqrt_add_norm_sub_sq`,
`TauCeti.hasFDerivAt_sqrt_add_norm_sub_sq` and `TauCeti.norm_fderiv_sqrt_add_norm_sub_sq_lt_one`
at `b = ε ^ 2`.
The regularization is useful in smooth cutoffs for propagation cones.

A smooth radius may also be asked to agree with the norm exactly far out, rather than
approximately: for `1 ≤ b` there is a smooth function `G ≥ 1` on a real inner product space equal
to `1` on the closed ball of radius `b` and to `‖x‖` outside the ball of radius `b + 1`
(`TauCeti.exists_contDiff_one_le_eq_norm`). Such functions are the radial weights of weighted
function spaces on exteriors of balls.
-/

public section

open scoped ContDiff InnerProductSpace

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Distance to `a` with a squared regularization parameter added under the square root. -/
noncomputable def smoothRadius (ε : ℝ) (a x : E) : ℝ :=
  √(ε ^ 2 + ‖x - a‖ ^ 2)

/-- The defining formula for the smooth radius. -/
theorem smoothRadius_def (ε : ℝ) (a x : E) :
    smoothRadius ε a x = √(ε ^ 2 + ‖x - a‖ ^ 2) := by
  rw [smoothRadius]

/-- The regularization never decreases the distance from the center. -/
theorem norm_sub_le_smoothRadius (ε : ℝ) (a x : E) : ‖x - a‖ ≤ smoothRadius ε a x := by
  rw [smoothRadius_def]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg ε))

/-- Nonzero regularization strictly increases the distance from the center. -/
theorem norm_sub_lt_smoothRadius {ε : ℝ} (hε : ε ≠ 0) (a x : E) :
    ‖x - a‖ < smoothRadius ε a x := by
  rw [smoothRadius_def]
  simpa only [Real.sqrt_sq (norm_nonneg (x - a))] using
    Real.sqrt_lt_sqrt (sq_nonneg ‖x - a‖)
      (lt_add_of_pos_left (‖x - a‖ ^ 2) (sq_pos_of_ne_zero hε))

/-- The regularized radius at its center is the absolute regularization parameter. -/
@[simp] theorem smoothRadius_self (ε : ℝ) (a : E) : smoothRadius ε a a = |ε| := by
  simp [smoothRadius_def, Real.sqrt_sq_eq_abs]

/-- Nonzero regularization makes the radius positive everywhere. -/
theorem smoothRadius_pos {ε : ℝ} (hε : ε ≠ 0) (a x : E) : 0 < smoothRadius ε a x :=
  (norm_nonneg _).trans_lt (norm_sub_lt_smoothRadius hε a x)

/-- The regularization increases the distance by at most the absolute parameter. -/
theorem smoothRadius_le_norm_sub_add_abs (ε : ℝ) (a x : E) :
    smoothRadius ε a x ≤ ‖x - a‖ + |ε| := by
  rw [smoothRadius_def, ← Real.sqrt_sq_eq_abs]
  exact sqrt_add_norm_sub_sq_le_norm_sub_add_sqrt (ε ^ 2) a x

/-- The displacement divided by the smoothed radius has norm less than one. -/
theorem norm_inv_smoothRadius_smul_sub_lt_one [NormedSpace ℝ E] {ε : ℝ} (hε : ε ≠ 0)
    (a x : E) : ‖(smoothRadius ε a x)⁻¹ • (x - a)‖ < 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (smoothRadius_pos hε a x)),
    ← div_eq_inv_mul, smoothRadius_def]
  exact norm_div_sqrt_add_norm_sq_lt_one (sq_pos_of_ne_zero hε) (x - a)

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The regularized radius is smooth in the spatial variable. -/
theorem contDiff_smoothRadius {ε : ℝ} (hε : ε ≠ 0) (a : F) {k : WithTop ℕ∞} :
    ContDiff ℝ k (smoothRadius ε a) := by
  rw [funext (smoothRadius_def ε a)]
  exact contDiff_sqrt_add_norm_sub_sq (sq_pos_of_ne_zero hε) a

/-- The derivative pairs the displacement with the direction and divides by the radius. -/
theorem hasFDerivAt_smoothRadius {ε : ℝ} (hε : ε ≠ 0) (a x : F) :
    HasFDerivAt (smoothRadius ε a) ((smoothRadius ε a x)⁻¹ • innerSL ℝ (x - a)) x := by
  rw [funext (smoothRadius_def ε a)]
  simpa only [smoothRadius_def] using
    (hasFDerivAt_sqrt_add_norm_sub_sq (b := ε ^ 2) (x₀ := a) (x := x)
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hε) (sq_nonneg ‖x - a‖)).ne')

/-- The Fréchet derivative has operator norm strictly less than one. -/
theorem norm_fderiv_smoothRadius_lt_one {ε : ℝ} (hε : ε ≠ 0) (a x : F) :
    ‖fderiv ℝ (smoothRadius ε a) x‖ < 1 := by
  rw [funext (smoothRadius_def ε a)]
  exact norm_fderiv_sqrt_add_norm_sub_sq_lt_one (sq_pos_of_ne_zero hε) a x

/-- **A smooth radius equal to the norm far out.** For `1 ≤ b` there is a smooth function `G ≥ 1`
on a real inner product space that equals `1` on the closed ball of radius `b` and equals `‖x‖`
outside the open ball of radius `b + 1`. -/
theorem exists_contDiff_one_le_eq_norm {b : ℝ} (hb : 1 ≤ b) :
    ∃ G : F → ℝ, ContDiff ℝ ∞ G ∧ (∀ x, 1 ≤ G x) ∧ (∀ x, ‖x‖ ≤ b → G x = 1) ∧
      ∀ x, b + 1 ≤ ‖x‖ → G x = ‖x‖ := by
  -- Take `1 + smoothTransition (‖x‖ - b) (‖x‖ - 1)`; the norm is smooth away from the ball of
  -- radius `b`, on which the correction vanishes.
  have hG0 (x : F) (hx : ‖x‖ ≤ b) : Real.smoothTransition (‖x‖ - b) * (‖x‖ - 1) = 0 := by
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx), zero_mul]
  refine ⟨fun x ↦ 1 + Real.smoothTransition (‖x‖ - b) * (‖x‖ - 1), ?_, fun x ↦ ?_,
    fun x hx ↦ by simp only [hG0 x hx, add_zero], fun x hx ↦ ?_⟩
  · refine contDiff_const.add (contDiff_iff_contDiffAt.2 fun x ↦ ?_)
    rcases lt_or_ge ‖x‖ b with hx | hx
    · exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx))
          fun y hy ↦ hG0 y (mem_ball_zero_iff.1 hy).le)
    · have hx0 : x ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le (hb.trans hx))
      exact (Real.smoothTransition.contDiffAt.comp x
        ((contDiffAt_norm ℝ hx0).sub contDiffAt_const)).mul
          ((contDiffAt_norm ℝ hx0).sub contDiffAt_const)
  · refine le_add_of_nonneg_right ?_
    rcases le_total ‖x‖ b with hx | hx
    · exact (hG0 x hx).ge
    · exact mul_nonneg (Real.smoothTransition.nonneg _) (by linarith)
  · beta_reduce
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    ring

end InnerProductSpace

end TauCeti
