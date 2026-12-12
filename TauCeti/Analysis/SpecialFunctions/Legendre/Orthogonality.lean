/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality

/-!
# Orthogonality of the Legendre polynomials

`TauCeti.integral_legP_succ` states that every positive-degree Legendre polynomial has
integral zero on `[-1, 1]`, by Jacobi orthogonality at parameters `0, 0`. As in the other
Legendre modules, `Pₙ(s)` is Mathlib's shifted Legendre polynomial evaluated at `(1 - s)/2`.
-/

public section

open Polynomial intervalIntegral

namespace TauCeti

/-- Every positive-degree Legendre polynomial has integral zero on `[-1, 1]`, with
`Pₙ(s)` written as the shifted Legendre polynomial at `(1 - s)/2`. -/
theorem integral_legP_succ (n : ℕ) :
    ∫ s in (-1 : ℝ)..1,
      ((shiftedLegendre (n + 1)).map (Int.castRingHom ℝ)).eval ((1 - s) / 2) = 0 := by
  rw [integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have := integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt (α := 0) (β := 0) (n := n + 1)
    (q := 1) (by norm_num) (by norm_num) (by rw [degree_one]; exact_mod_cast n.succ_pos)
  simpa [jacobiMeasure_zero_zero, jacobi_zero_zero_eq_shiftedLegendre_comp, eval_comp,
    div_eq_mul_inv, mul_comm] using this

end TauCeti
