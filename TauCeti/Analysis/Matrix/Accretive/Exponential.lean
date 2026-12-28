/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Matrix.Accretive

import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Strict accretivity of exponentials of small matrices

The exponential of a complex square matrix `Z` satisfies `‖exp Z - 1‖ ≤ Real.exp ‖Z‖ - 1` in the
Frobenius norm, so it is strictly accretive (`Matrix.IsStrictlyAccretive`) as soon as
`‖Z‖ < log 2`. The same holds for a product of three exponentials, with the sum of the three norms
in place of `‖Z‖`. Such products arise when the exponential of a small matrix is multiplied on both
sides by exponentials of small triangular matrices, as for `Matrix.reducedExp`.

## Main results

* `Matrix.isStrictlyAccretive_exp`: `exp Z` is strictly accretive if `‖Z‖ < log 2`.
* `Matrix.isStrictlyAccretive_exp_mul_exp_mul_exp`: `exp A * exp Z * exp B` is strictly accretive if
  `‖A‖ + ‖Z‖ + ‖B‖ < log 2`.
-/

public section

open scoped Matrix.Norms.Frobenius
open NormedSpace

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- A product of exponentials of three complex matrices whose Frobenius norms have sum less than
`log 2` is strictly accretive. -/
theorem isStrictlyAccretive_exp_mul_exp_mul_exp {A Z B : Matrix ι ι ℂ}
    (h : ‖A‖ + ‖Z‖ + ‖B‖ < Real.log 2) : (exp A * exp Z * exp B).IsStrictlyAccretive := by
  have : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ _
  refine isStrictlyAccretive_of_frobenius_norm_sub_one_lt ?_
  have hexp (X : Matrix ι ι ℂ) : ‖exp X - 1‖ ≤ Real.exp ‖X‖ - 1 := TauCeti.norm_exp_sub_one_le X
  have h0 (X : Matrix ι ι ℂ) : 0 ≤ Real.exp ‖X‖ - 1 := (norm_nonneg _).trans (hexp X)
  -- Expand the product around `1`; no bound on the Frobenius norm of `1` is needed.
  have hsum : exp A * exp Z * exp B - 1 = (exp A - 1) + (exp Z - 1) + (exp B - 1) +
      (exp A - 1) * (exp Z - 1) +
        ((exp A - 1) + (exp Z - 1) + (exp A - 1) * (exp Z - 1)) * (exp B - 1) := by
    noncomm_ring
  have hle : ‖exp A * exp Z * exp B - 1‖ ≤ Real.exp (‖A‖ + ‖Z‖ + ‖B‖) - 1 := by
    grw [hsum, norm_add_le, norm_add_le, norm_add_le, norm_add_le, norm_mul_le, norm_mul_le,
      norm_add_le, norm_add_le, norm_mul_le, hexp A, hexp Z, hexp B]
    · rw [Real.exp_add, Real.exp_add]
      exact le_of_eq (by ring)
    all_goals
      have := h0 A
      have := h0 Z
      positivity
  have hlt := (Real.lt_log_iff_exp_lt two_pos).1 h
  linarith

/-- The exponential of a complex matrix of Frobenius norm less than `log 2` is strictly
accretive. -/
theorem isStrictlyAccretive_exp {Z : Matrix ι ι ℂ} (hZ : ‖Z‖ < Real.log 2) :
    (exp Z).IsStrictlyAccretive := by
  simpa using isStrictlyAccretive_exp_mul_exp_mul_exp (A := 0) (Z := Z) (B := 0) (by simpa using hZ)

end Matrix
