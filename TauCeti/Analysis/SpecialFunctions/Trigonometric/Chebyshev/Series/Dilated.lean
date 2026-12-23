/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.Polynomial.Chebyshev.Derivative
import TauCeti.RingTheory.Polynomial.Chebyshev.Eval

/-!
# Chebyshev expansions on the interval `[-2, 2]`

On `[-2, 2]` the natural variable is `x = 2 cos θ`, and the rescaled Chebyshev polynomials `Cₖ` and
`Sₖ`, which satisfy `Cₖ(2 cos θ) = 2 cos kθ` and `Sₖ(2 cos θ) sin θ = sin (k + 1)θ`, replace `Tₖ`
and `Uₖ`. The coefficients of a function `p` in this variable are the Chebyshev coefficients
`aₖ = chebyshevCoeff (fun x ↦ p (2 * x)) k` of its dilate, so that
`p(2 cos θ) = a₀ + ∑ aₖ cos kθ`. For a real polynomial `p` this is the finite expansion
`p = a₀ + ∑ (aₖ / 2) Cₖ` (`TauCeti.eq_C_add_sum_chebyshevC`), and differentiating it with
`Cₖ' = k Sₖ₋₁` gives the expansion of `p'` in the polynomials `Sₖ`
(`TauCeti.derivative_eq_sum_chebyshevS`). The polynomials `Cₘ` themselves have the single nonzero
coefficient `2` (`TauCeti.chebyshevCoeff_eval_two_mul_chebyshevC`). The coefficients are linear in
`p` (`TauCeti.chebyshevCoeff_eval_two_mul_sum_smul`).

## References

* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC (2003), §1.3.
-/

public section

open Finset Polynomial

namespace TauCeti

/-- Since `Cₘ(2 cos θ) = 2 cos mθ`, the only nonzero coefficient of `Cₘ` on `[-2, 2]` is the one of
index `m`, which is `2`. -/
@[simp]
theorem chebyshevCoeff_eval_two_mul_chebyshevC (m k : ℕ) :
    chebyshevCoeff (fun x ↦ (Chebyshev.C ℝ m).eval (2 * x)) k = if k = m then 2 else 0 := by
  simp only [Chebyshev.C_eval_two_mul]
  refine (chebyshevCoeff_smul (2 : ℝ) (fun x ↦ (Chebyshev.T ℝ m).eval x) k).trans ?_
  simp

/-- The coefficients on `[-2, 2]` of a linear combination of real polynomials are the linear
combinations of their coefficients. -/
theorem chebyshevCoeff_eval_two_mul_sum_smul {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (p : ι → ℝ[X]) (k : ℕ) :
    chebyshevCoeff (fun x ↦ (∑ i ∈ s, t i • p i).eval (2 * x)) k =
      ∑ i ∈ s, t i * chebyshevCoeff (fun x ↦ (p i).eval (2 * x)) k := by
  have h : (fun x ↦ (∑ i ∈ s, t i • p i).eval (2 * x)) =
      ∑ i ∈ s, t i • fun x ↦ (p i).eval (2 * x) := by
    ext x
    simp [eval_finsetSum]
  rw [h, chebyshevCoeff_finsetSum s k fun i _ ↦
    Continuous.intervalIntegrable (by simp only [Pi.smul_apply]; fun_prop) _ _]
  simp only [chebyshevCoeff_smul, smul_eq_mul]

/-- The expansion `p = a₀ + ∑ (aₖ / 2) Cₖ` over `1 ≤ k ≤ d` of a real polynomial of degree at most
`d`, where `p(2 cos θ) = a₀ + ∑ aₖ cos kθ`. -/
theorem eq_C_add_sum_chebyshevC (p : ℝ[X]) {d : ℕ} (hd : p.natDegree ≤ d) :
    p = C (chebyshevCoeff (fun x ↦ p.eval (2 * x)) 0) +
      ∑ k ∈ range d, (chebyshevCoeff (fun x ↦ p.eval (2 * x)) (k + 1) / 2) •
        Chebyshev.C ℝ (k + 1 : ℕ) := by
  have hdeg : (p.comp (2 * X)).degree ≤ d := by
    refine natDegree_le_iff_degree_le.1 (natDegree_comp_le.trans ?_)
    rw [← C_ofNat, natDegree_C_mul_X _ two_ne_zero, mul_one]
    exact hd
  refine Polynomial.funext fun x ↦ ?_
  have h := congrFun (chebyshevProj_eval_of_degree_le d hdeg) (x / 2)
  simp only [chebyshevProj_def, sum_range_succ', eval_comp, eval_mul, eval_ofNat, eval_X,
    smul_eq_mul, Nat.cast_zero, Chebyshev.T_zero, eval_one, one_mul,
    mul_div_cancel₀ x (two_ne_zero' ℝ)] at h
  rw [eval_add, eval_C, eval_finsetSum, ← h, add_comm]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := Chebyshev.C_eval_two_mul ℝ (k + 1 : ℕ) (x / 2)
  rw [mul_div_cancel₀ x two_ne_zero] at hk
  rw [eval_smul, smul_eq_mul, hk]
  ring

/-- If `p(2 cos θ) = a₀ + ∑ aₖ cos kθ`, the derivative of the polynomial `p` is
`∑ (k aₖ / 2) Sₖ₋₁`. -/
theorem derivative_eq_sum_chebyshevS (p : ℝ[X]) {d : ℕ} (hd : p.natDegree ≤ d) :
    derivative p = ∑ k ∈ range d,
      ((k + 1) * chebyshevCoeff (fun x ↦ p.eval (2 * x)) (k + 1) / 2) • Chebyshev.S ℝ k := by
  conv_lhs => rw [eq_C_add_sum_chebyshevC p hd]
  rw [derivative_add, derivative_C, zero_add, derivative_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [derivative_smul, Chebyshev.C_derivative_eq_S, Nat.cast_succ, add_sub_cancel_right]
  simp only [smul_eq_C_mul, map_mul, map_add, map_natCast, map_one, Int.cast_add,
    Int.cast_natCast, Int.cast_one, mul_div_assoc]
  ring

end TauCeti
