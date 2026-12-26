/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.BestApproximation
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Interpolation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Tactic.FinCases

/-!
# Exact errors of best polynomial approximation on `[-1, 1]`

Chebyshev's alternation theorem detects when an interpolant is also a best approximation.
For `x ↦ x ^ (n + 1)`, interpolate at the roots of `T (n + 1)`. By
`TauCeti.sub_eval_interpolate_chebyshevRoot_pow` the error is `T (n + 1) / 2 ^ n`.
Mathlib's `Polynomial.Chebyshev.eval_T_real_node` gives its alternating extrema, so the
interpolant is optimal among polynomials of degree at most `n`. For the square this gives
the constant `1 / 2`, even though linear terms are allowed.

For the exponential the best constant is `cosh 1`, the midpoint of the two endpoint values.
The endpoint errors are `-sinh 1` and `sinh 1` (the degree-zero case of Qiyu Sun,
*Elementary Approximation Theory*, Corollary 3.5.3).
-/

public section

namespace TauCeti.Examples.BestApproximation

open Polynomial Polynomial.Chebyshev Set Real

/-- The interpolant of `x ↦ x ^ (n + 1)` at the `n + 1` Chebyshev roots is a best approximation
of degree at most `n`. Its error alternates between `±2⁻ⁿ` at the `n + 2` Chebyshev extrema. -/
theorem norm_sub_interpolate_and_bestApproxError_X_pow_succ (n : ℕ) :
    ‖(X ^ (n + 1) : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
      (Lagrange.interpolate (Finset.range (n + 1)) (chebyshevRoot (n + 1))
        (fun i ↦ chebyshevRoot (n + 1) i ^ (n + 1))).toContinuousMapOn (Icc (-1) 1)‖ =
        ((2 : ℝ) ^ n)⁻¹ ∧
    bestApproxError (-1) 1 n ((X ^ (n + 1) : ℝ[X]).toContinuousMapOn (Icc (-1) 1)) =
      ((2 : ℝ) ^ n)⁻¹ := by
  -- Negating the nodes lists the extrema in increasing order.
  let x : Fin (n + 2) → Icc (-1 : ℝ) 1 := fun i ↦
    ⟨-node (n + 1) i, abs_le.mp (by rw [abs_neg]; exact abs_le.mpr node_mem_Icc)⟩
  have hx : StrictMono x := fun i j hij ↦
    neg_lt_neg (node_lt (Nat.le_of_lt_succ j.isLt) hij)
  refine norm_sub_eq_and_bestApproxError_eq_of_alternating ?_ ?_ hx
    (neg_one_pow_eq_or ℝ (n + 1)) ?_
  · rw [natDegree_le_iff_degree_le]
    simpa only [Finset.card_range, Nat.add_sub_cancel] using Lagrange.degree_interpolate_le
      (fun i ↦ chebyshevRoot (n + 1) i ^ (n + 1)) (chebyshevRoot_injOn (n + 1))
  · intro t
    simp only [toContinuousMapOn_apply, toContinuousMap_apply, eval_pow, eval_X,
      sub_eval_interpolate_chebyshevRoot_pow, abs_div, abs_pow,
      abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    rw [← one_div]
    exact div_le_div_of_nonneg_right (abs_eval_T_real_le_one _ (abs_le.mpr t.property))
      (by positivity)
  · intro i
    have hi : i.val ∈ Finset.Iic (n + 1) := Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)
    simp only [x, toContinuousMapOn_apply, toContinuousMap_apply, eval_pow, eval_X,
      sub_eval_interpolate_chebyshevRoot_pow]
    rw [← Nat.cast_succ, T_eval_neg, Int.cast_negOnePow_natCast,
      eval_T_real_node hi, div_eq_mul_inv]

/-- The best affine approximation to the square is the constant `1 / 2`, with errors
`1 / 2, -1 / 2, 1 / 2` at `-1, 0, 1`. -/
theorem norm_sub_C_and_bestApproxError_X_sq :
    ‖(X ^ 2 : ℝ[X]).toContinuousMapOn (Icc (-1) 1) -
      (C (1 / 2 : ℝ)).toContinuousMapOn (Icc (-1) 1)‖ = 1 / 2 ∧
    bestApproxError (-1) 1 1 ((X ^ 2 : ℝ[X]).toContinuousMapOn (Icc (-1) 1)) = 1 / 2 := by
  have h : Lagrange.interpolate (Finset.range 2) (chebyshevRoot 2)
      (fun i ↦ chebyshevRoot 2 i ^ 2) = C (1 / 2 : ℝ) := by
    apply Polynomial.funext
    intro t
    have ht := sub_eval_interpolate_chebyshevRoot_pow 1 t
    norm_num [T_two, -Lagrange.interpolate_apply] at ht ⊢
    linarith
  simpa only [one_add_one_eq_two, h, pow_one, one_div] using
    norm_sub_interpolate_and_bestApproxError_X_pow_succ 1

/-- The best constant approximation to the exponential is `cosh 1`, with error `sinh 1`
attained with opposite signs at the endpoints. -/
theorem norm_sub_C_and_bestApproxError_exp :
    ‖(⟨fun t ↦ exp t, by fun_prop⟩ : C(Icc (-1 : ℝ) 1, ℝ)) -
      (C (cosh 1)).toContinuousMapOn (Icc (-1) 1)‖ = sinh 1 ∧
    bestApproxError (-1) 1 0 ⟨fun t ↦ exp t, by fun_prop⟩ = sinh 1 := by
  let x : Fin 2 → Icc (-1 : ℝ) 1 := ![⟨-1, by simp⟩, ⟨1, by simp⟩]
  have hx : StrictMono x := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    norm_num [x, Subtype.mk_lt_mk]
  refine norm_sub_eq_and_bestApproxError_eq_of_alternating (by simp) ?_ hx
    (σ := -1) (Or.inr rfl) ?_
  · intro t
    simp only [ContinuousMap.coe_mk, eval_C, abs_le]
    constructor
    · linarith [exp_le_exp.mpr t.property.1, cosh_sub_sinh 1]
    · linarith [exp_le_exp.mpr t.property.2, cosh_add_sinh 1]
  · intro i
    fin_cases i <;> norm_num [x, exp_sub_cosh, ← cosh_sub_sinh]

end TauCeti.Examples.BestApproximation
