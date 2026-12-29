/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation

/-!
# Algebraic logarithmic height of a pants seam

For `X = !![a, b; c, d]` in `SL(2, ℝ)`, the logarithmic height is `log (-b / c) / 2`.
The ratio is positive whenever `b * c < 0`, in particular under the trace inequalities in
`Matrix.SpecialLinearGroup.off_diag_mul_neg_of_trace_nonneg_of_trace_dilation_mul_nonpos`.
Conjugation by `dilation t` adds the signed arclength `t` to the height whenever both
off-diagonal entries are nonzero.

## Main declarations

* `Matrix.SpecialLinearGroup.pantsSeamLogHeight` is the logarithmic height from the entry ratio.
* `Matrix.SpecialLinearGroup.pantsSeamLogHeight_dilation_conj` gives the change of height.

The common-foot formula `√(-b / c)` in the public low-dimensional topology formalization motivates
the coordinate.
[Common-foot formula](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/HyperbolicCommonFootParameter.lean#L72-L88),
[Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

noncomputable section

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-- The algebraic seam log height from the off-diagonal entries of `X`. -/
def pantsSeamLogHeight (X : SL(2, ℝ)) : ℝ :=
  Real.log (-X 0 1 / X 1 0) / 2

theorem pantsSeamLogHeight_def (X : SL(2, ℝ)) :
    X.pantsSeamLogHeight = Real.log (-X 0 1 / X 1 0) / 2 :=
  (rfl)

/-- Conjugation by `dilation t` adds `t` to the log height when both off-diagonal entries
are nonzero. -/
@[simp]
theorem pantsSeamLogHeight_dilation_conj (t : ℝ) (X : SL(2, ℝ))
    (h01 : X 0 1 ≠ 0) (h10 : X 1 0 ≠ 0) :
    (dilation t * X * dilation (-t)).pantsSeamLogHeight = X.pantsSeamLogHeight + t := by
  simp only [pantsSeamLogHeight_def, dilation_conj_apply_zero_one, dilation_conj_apply_one_zero]
  rw [← mul_neg, mul_div_mul_comm, ← Real.exp_sub,
    Real.log_mul (Real.exp_ne_zero _) (div_ne_zero (neg_ne_zero.mpr h01) h10), Real.log_exp]
  ring

end Matrix.SpecialLinearGroup
