/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Real.Sqrt

/-!
# A smooth approximation to distance from a point

On a real inner product space the radius `√(ε² + ‖x - a‖²)` is smooth for nonzero `ε`.
Its Fréchet derivative has operator norm strictly less than one. The derivative specializes
`TauCeti.hasFDerivAt_sqrt_add_norm_sub_sq` at `b = ε ^ 2`.
The regularization is useful in smooth cutoffs for propagation cones.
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
  rw [smoothRadius_def]
  calc
    √(ε ^ 2 + ‖x - a‖ ^ 2) ≤ √(ε ^ 2) + √(‖x - a‖ ^ 2) :=
      Real.sqrt_add_le_add_sqrt _ _
    _ = ‖x - a‖ + |ε| := by rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _), add_comm]

/-- The displacement divided by the smoothed radius has norm less than one. -/
theorem norm_smoothRadius_scaled_sub_lt_one [NormedSpace ℝ E] {ε : ℝ} (hε : ε ≠ 0) (a x : E) :
    ‖(smoothRadius ε a x)⁻¹ • (x - a)‖ < 1 := by
  have hpos := smoothRadius_pos hε a x
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), ← div_eq_inv_mul]
  exact (div_lt_one hpos).2 (norm_sub_lt_smoothRadius hε a x)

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
  have h : ‖fderiv ℝ (smoothRadius ε a) x‖ = ‖x - a‖ / smoothRadius ε a x := by
    rw [funext (smoothRadius_def ε a)]
    exact (norm_fderiv_sqrt_add_norm_sub_sq (b := ε ^ 2) (x₀ := a) (x := x)
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hε) (sq_nonneg ‖x - a‖)).ne')
  rw [h]
  exact (div_lt_one (smoothRadius_pos hε a x)).2 (norm_sub_lt_smoothRadius hε a x)

end InnerProductSpace

end TauCeti
