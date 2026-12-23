/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Square-root substitution on a half-line

`MeasureTheory.lintegral_Ioi_sqrt_sq_add` changes variables from `t > √q` to `r > 0`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- Substitute `t = √(r² + q)` in a lower integral over `(√q, ∞)`. -/
theorem lintegral_Ioi_sqrt_sq_add {q : ℝ} (hq : 0 ≤ q) (u : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi √q, u t = ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r / √(r ^ 2 + q)) * u √(r ^ 2 + q) := by
  have himage : (fun r : ℝ ↦ √(r ^ 2 + q)) '' Ioi 0 = Ioi √q := by
    simpa only [Real.sq_sqrt hq, abs_of_nonneg (Real.sqrt_nonneg q)] using
      Real.image_sqrt_sq_add_sq_Ioi (√q)
  rw [← himage]
  refine lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi (fun r hr ↦ ?_)
    (fun r hr s _ hrs ↦ ?_) u
  · have hpos : 0 < r ^ 2 + q := add_pos_of_pos_of_nonneg (pow_pos (mem_Ioi.1 hr) 2) hq
    exact (Real.hasDerivAt_sqrt_sq_add r hpos.ne').hasDerivWithinAt
  · have : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (mem_Ioi.1 hr).le hrs 2
    exact Real.sqrt_le_sqrt (by linarith)

end MeasureTheory
