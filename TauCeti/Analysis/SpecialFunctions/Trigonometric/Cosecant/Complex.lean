/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exponential decay of the complex cosecant

Away from the real axis the complex cosecant decays exponentially: if `0 < a ≤ |Im z|`, then
`‖(sin z)⁻¹‖ ≤ 2/(1 - e^{-2a}) · e^{-|Im z|}` (`Complex.norm_inv_sin_le_of_le_abs_im`). This follows
from `|sinh (Im z)| ≤ ‖sin z‖` (`Complex.abs_sinh_im_le_norm_sin`) and
`sinh y = e^y (1 - e^{-2y})/2`. The constant depends only on the distance `a` from the real axis,
which gives uniform geometric bounds for series of cosecants over the points of a lattice.

The bound is adapted from B. Braams, `lean-DLMF`,
`DLMF/JacobiElliptic/EisensteinSinTerms.lean` (`norm_one_div_sin_le`),
<https://github.com/bjbraams/lean-DLMF>.
-/

public section

namespace Complex

/-- **Exponential decay of the cosecant.** If `0 < a ≤ |Im z|`, then
`‖(sin z)⁻¹‖ ≤ 2/(1 - e^{-2a}) · e^{-|Im z|}`. -/
theorem norm_inv_sin_le_of_le_abs_im {z : ℂ} {a : ℝ} (ha : 0 < a) (h : a ≤ |z.im|) :
    ‖(sin z)⁻¹‖ ≤ 2 / (1 - Real.exp (-(2 * a))) * Real.exp (-|z.im|) := by
  have hd : 0 < 1 - Real.exp (-(2 * a)) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    linarith
  -- `e^{-|y|} ≤ e^{|y|} e^{-2a}`, so `sinh |y| ≥ e^{|y|} (1 - e^{-2a})/2`
  have he : Real.exp (-|z.im|) ≤ Real.exp |z.im| * Real.exp (-(2 * a)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hlow : Real.exp |z.im| * (1 - Real.exp (-(2 * a))) / 2 ≤ ‖sin z‖ := by
    refine le_trans ?_ (abs_sinh_im_le_norm_sin z)
    rw [Real.abs_sinh, Real.sinh_eq]
    linarith
  calc ‖(sin z)⁻¹‖ = ‖sin z‖⁻¹ := norm_inv _
    _ ≤ (Real.exp |z.im| * (1 - Real.exp (-(2 * a))) / 2)⁻¹ :=
      inv_anti₀ (by positivity) hlow
    _ = 2 / (1 - Real.exp (-(2 * a))) * Real.exp (-|z.im|) := by
      have h1 : Real.exp |z.im| * Real.exp (-|z.im|) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      field_simp
      linear_combination -h1

end Complex
