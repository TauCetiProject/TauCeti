/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Norm
import Mathlib.Tactic.Linarith

/-!
# A smooth approximation to distance from a point

The radius `√(ε² + ‖x - a‖²)` is smooth for nonzero `ε`. Its gradient is the displacement
from the center divided by the smoothed radius, so it has norm strictly less than one.
For the derivative, specialize `TauCeti.hasFDerivAt_sqrt_add_norm_sub_sq` at
`b = ε ^ 2`. The regularization is useful in smooth cutoffs for propagation cones.
-/

public section

open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E]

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

/-- The regularization increases the distance by at most the absolute parameter. -/
theorem smoothRadius_le_norm_sub_add_abs (ε : ℝ) (a x : E) :
    smoothRadius ε a x ≤ ‖x - a‖ + |ε| := by
  rw [smoothRadius_def, Real.sqrt_le_iff]
  refine ⟨add_nonneg (norm_nonneg _) (abs_nonneg _), ?_⟩
  nlinarith [sq_abs ε, mul_nonneg (norm_nonneg (x - a)) (abs_nonneg ε)]

/-- The vector representing the derivative of the smoothed radius has norm less than one. -/
theorem norm_smoothRadius_gradient_lt_one [NormedSpace ℝ E] {ε : ℝ} (hε : ε ≠ 0) (a x : E) :
    ‖(smoothRadius ε a x)⁻¹ • (x - a)‖ < 1 := by
  have hlt := norm_sub_lt_smoothRadius hε a x
  have hpos := (norm_nonneg (x - a)).trans_lt hlt
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), ← div_eq_inv_mul]
  exact (div_lt_one hpos).2 hlt

variable [InnerProductSpace ℝ E]

/-- The regularized radius is smooth in the spatial variable. -/
theorem contDiff_smoothRadius {ε : ℝ} (hε : ε ≠ 0) (a : E) {k : WithTop ℕ∞} :
    ContDiff ℝ k (smoothRadius ε a) := by
  change ContDiff ℝ k (fun x : E ↦ √(ε ^ 2 + ‖x - a‖ ^ 2))
  exact (contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)).sqrt
    fun x ↦ (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hε) (sq_nonneg ‖x - a‖)).ne'

end TauCeti
