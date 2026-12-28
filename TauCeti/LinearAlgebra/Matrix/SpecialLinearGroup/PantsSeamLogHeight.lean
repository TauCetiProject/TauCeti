/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Algebraic logarithmic height of a pants seam

For `X = !![a, b; c, d]` in `SL(2, ℝ)`, a nonnegative trace of `X` and a nonpositive trace of
`dilation s * X` force `b * c < 0` for any real `s`. The logarithmic height `log (-b / c) / 2`
then uses a positive ratio. Conjugation by `dilation t` adds the signed arclength `t` to the
height whenever both off-diagonal entries are nonzero.

## Main declarations

* `Matrix.SpecialLinearGroup.off_diag_mul_neg_of_trace_nonneg_of_trace_dilation_mul_nonpos`
  gives the opposite signs of the off-diagonal entries.
* `Matrix.SpecialLinearGroup.pantsSeamLogHeight` is the logarithmic height from the entry ratio.
* `Matrix.SpecialLinearGroup.pantsSeamLogHeight_dilation_conj` gives the change of height.

The common-foot formula `√(-b / c)` in the public low-dimensional topology formalization motivates
the coordinate. That formalization also derives entry signs in a contraction diagonal frame.
[Common-foot formula](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/HyperbolicCommonFootParameter.lean#L72-L88),
[contraction diagonal signs](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Hyperbolic/Reflection/PantsPeripheralDiagonalNormalization.lean#L41-L67),
[Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

noncomputable section

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-- If `X` has nonnegative trace and `dilation s * X` has nonpositive trace, then the
off-diagonal entries of `X` have opposite signs. -/
theorem off_diag_mul_neg_of_trace_nonneg_of_trace_dilation_mul_nonpos {s : ℝ}
    {X : SL(2, ℝ)} (hX : 0 ≤ (X : Matrix (Fin 2) (Fin 2) ℝ).trace)
    (hDX : ((dilation s * X : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace ≤ 0) :
    X 0 1 * X 1 0 < 0 := by
  rw [Matrix.trace_fin_two] at hX
  have htrace : ((dilation s * X : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      Real.exp (s / 2) * X 0 0 + Real.exp (-(s / 2)) * X 1 1 := by
    rw [coe_mul, coe_dilation, ← Matrix.diagonal_vec2, Matrix.trace_fin_two]
    simp only [Matrix.diagonal_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [htrace] at hDX
  have hdiag : X 0 0 * X 1 1 ≤ 0 := by
    refine le_of_not_gt fun hpos ↦ ?_
    rcases mul_pos_iff.mp hpos with ⟨ha, hd⟩ | ⟨ha, hd⟩
    · exact hDX.not_gt (add_pos (mul_pos (Real.exp_pos _) ha) (mul_pos (Real.exp_pos _) hd))
    · exact hX.not_gt (add_neg ha hd)
  linarith only [hdiag, X.fin_two_mul_sub_mul_eq_one]

/-- The algebraic seam log height from the off-diagonal entries of `X`. -/
def pantsSeamLogHeight (X : SL(2, ℝ)) : ℝ :=
  Real.log (-X 0 1 / X 1 0) / 2

theorem pantsSeamLogHeight_def (X : SL(2, ℝ)) :
    X.pantsSeamLogHeight = Real.log (-X 0 1 / X 1 0) / 2 :=
  (rfl)

/-- Conjugation by `dilation t` adds `t` to the log height when both off-diagonal entries
are nonzero. -/
theorem pantsSeamLogHeight_dilation_conj (t : ℝ) (X : SL(2, ℝ))
    (h01 : X 0 1 ≠ 0) (h10 : X 1 0 ≠ 0) :
    (dilation t * X * dilation (-t)).pantsSeamLogHeight = X.pantsSeamLogHeight + t := by
  simp only [pantsSeamLogHeight_def, dilation_conj_apply_zero_one, dilation_conj_apply_one_zero]
  rw [← mul_neg, mul_div_mul_comm, ← Real.exp_sub,
    Real.log_mul (Real.exp_ne_zero _) (div_ne_zero (neg_ne_zero.mpr h01) h10), Real.log_exp]
  ring

end Matrix.SpecialLinearGroup
