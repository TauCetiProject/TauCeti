/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.LoewnerCriterion
import TauCeti.Analysis.MeanInequalities.LogMean
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Failure of matrix monotonicity for the exponential

`TauCeti.not_isMatrixMonotoneOn_exp` answers the operator-monotonicity part of
R. Bhatia, *Matrix Analysis* (1997), Problem V.5.1, p. 147. At distinct points the
exponential's divided difference is the logarithmic mean of its endpoint values.
By `TauCeti.sqrt_mul_lt_logMean` this strictly exceeds their geometric mean,
contradicting the two-point Loewner inequality.
-/

public section

open Set Real

namespace TauCeti

/-- The exponential is not matrix monotone of order two on any set with nonempty interior,
in particular on the whole real line. -/
theorem not_isMatrixMonotoneOn_exp {I : Set ℝ} (hI : (interior I).Nonempty) :
    ¬ IsMatrixMonotoneOn 2 exp I := by
  intro hf
  obtain ⟨x, hx⟩ := hI
  obtain ⟨y, hy, hxy : x < y⟩ :=
    nonempty_nhds_inter_Ioi (isOpen_interior.mem_nhds hx) (not_isMax x)
  have h := hf.dslope_sq_le_deriv_mul_deriv le_rfl hx hy
    differentiableAt_exp differentiableAt_exp
  rw [Real.deriv_exp, dslope_exp_eq_logMean] at h
  exact (sqrt_mul_lt_logMean (exp_pos x) (exp_pos y) (exp_injective.ne hxy.ne)).not_ge
    (le_sqrt_of_sq_le h)

end TauCeti
