/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.LoewnerCriterion
import TauCeti.Analysis.Calculus.DSlope.Basic
import TauCeti.Analysis.MeanInequalities.LogMean
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The two-point Loewner inequality

At two interior points of differentiability, matrix monotonicity of order at least two
bounds the square of the secant slope by the product of the derivatives. This necessary
condition detects failure of matrix monotonicity even on arbitrarily short intervals.
For the exponential the secant slope between distinct points is the logarithmic mean
of the endpoint values, which strictly exceeds their geometric mean.

The exponential counterexample answers R. Bhatia, *Matrix Analysis* (1997), Problem V.5.1,
p. 147. We use the Loewner criterion and the strict mean comparison
`TauCeti.sqrt_mul_lt_logMean`.
-/

public section

open Set Real
open scoped ComplexOrder

namespace TauCeti

/-- The two-point Loewner inequality at interior points of differentiability.
Only the two indicated derivatives are needed. -/
theorem IsMatrixMonotoneOn.dslope_sq_le_deriv_mul_deriv {n : ℕ} {f : ℝ → ℝ} {I : Set ℝ}
    (hf : IsMatrixMonotoneOn n f I) (hn : 2 ≤ n) {x y : ℝ}
    (hx : x ∈ interior I) (hy : y ∈ interior I)
    (hfx : DifferentiableAt ℝ f x) (hfy : DifferentiableAt ℝ f y) :
    dslope f x y ^ 2 ≤ deriv f x * deriv f y := by
  have hL := (hf.mono interior_subset).posSemidef_loewnerMatrix (x := ![x, y])
    (by simpa using hn) isOpen_interior
    (by simp [Fin.forall_fin_two, hx, hy]) (by simp [Fin.forall_fin_two, hfx, hfy])
  have hd := hL.det_nonneg
  simp only [Matrix.det_fin_two, loewnerMatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, dslope_same, dslope_comm f y x, ← RCLike.ofReal_mul,
    ← RCLike.ofReal_sub, RCLike.ofReal_nonneg] at hd
  simpa only [sq] using sub_nonneg.mp hd

/-- The exponential is not matrix monotone of order two on any set with nonempty interior,
in particular on the whole real line. -/
theorem not_isMatrixMonotoneOn_exp {I : Set ℝ} (hI : (interior I).Nonempty) :
    ¬ IsMatrixMonotoneOn 2 exp I := by
  intro hf
  obtain ⟨x, hx⟩ := hI
  obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isOpen_interior.mem_nhds hx)
  obtain ⟨y, hxy, hyb⟩ := exists_between hxb
  have hy : y ∈ interior I := hab ⟨hax.trans hxy, hyb⟩
  have h := hf.dslope_sq_le_deriv_mul_deriv le_rfl hx hy
    differentiableAt_exp differentiableAt_exp
  rw [Real.deriv_exp] at h
  have hmean : dslope exp x y = logMean (exp x) (exp y) := by
    rw [dslope_of_ne _ hxy.ne', slope_def_field, logMean_comm,
      logMean_of_ne (exp_injective.ne hxy.ne'), log_exp, log_exp]
  rw [hmean] at h
  exact (sqrt_mul_lt_logMean (exp_pos x) (exp_pos y) (exp_injective.ne hxy.ne)).not_ge
    (le_sqrt_of_sq_le h)

end TauCeti
