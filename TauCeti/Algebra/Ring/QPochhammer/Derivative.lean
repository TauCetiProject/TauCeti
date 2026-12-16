/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import TauCeti.Algebra.Ring.QPochhammer.Basic

/-!
# The derivative of the normalized q-factorial at one

The q-factorial specializes to `n!` at one. After dividing by `n!`,
its derivative at one is `n * (n - 1) / 4`.

## Main results

* `TauCeti.eval_one_derivative_normalized_qFactorial`: The normalized derivative at one.

## References

* W. J. G. Ong, *The Habiro Ring of a Number Field*, Definition 1.1.
-/

public section

namespace TauCeti

open Finset Polynomial

/-- Twice the derivative at one of the first `n` powers of `X` summed together. -/
private theorem two_mul_eval_one_derivative_geom_sum (n : ℕ) :
    2 * ((∑ j ∈ range n, (X : ℚ[X]) ^ j).derivative.eval 1) =
      (n : ℚ) * ((n : ℚ) - 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, derivative_add, eval_add]
    have hpow : (((X : ℚ[X]) ^ n).derivative).eval 1 = (n : ℚ) := by
      simp [derivative_pow]
    rw [hpow, Nat.cast_succ]
    linear_combination ih

/-- Four times the derivative of the q-factorial at one, before normalization. -/
private theorem four_mul_eval_one_derivative_qFactorial (n : ℕ) :
    4 * (qFactorial (X : ℚ[X]) n).derivative.eval 1 =
      (n : ℚ) * ((n : ℚ) - 1) * (n.factorial : ℚ) := by
  induction n with
  | zero => norm_num [qFactorial_zero]
  | succ n ih =>
    have hgeom := two_mul_eval_one_derivative_geom_sum (n + 1)
    simp only [qFactorial_succ, derivative_mul, eval_add, eval_mul, eval_qFactorial,
      eval_X, qFactorial_base_one, eval_geom_sum, one_geom_sum, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    simp only [Nat.cast_succ] at hgeom
    linear_combination ((n : ℚ) + 1) * ih + (2 * (n.factorial : ℚ)) * hgeom

/-- The derivative at one of the q-factorial divided by the ordinary factorial
is `n * (n - 1) / 4`, with the subtraction taken in `ℚ`. -/
theorem eval_one_derivative_normalized_qFactorial (n : ℕ) :
    (C ((n.factorial : ℚ)⁻¹) * qFactorial (X : ℚ[X]) n).derivative.eval 1 =
      (n : ℚ) * ((n : ℚ) - 1) / 4 := by
  have hn : (n.factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
  apply (eq_div_iff (by norm_num : (4 : ℚ) ≠ 0)).2
  calc
    ((n.factorial : ℚ)⁻¹ * (qFactorial (X : ℚ[X]) n).derivative.eval 1) * 4 =
        (n.factorial : ℚ)⁻¹ * (4 * (qFactorial (X : ℚ[X]) n).derivative.eval 1) := by
      ring
    _ = (n : ℚ) * ((n : ℚ) - 1) := by
      rw [four_mul_eval_one_derivative_qFactorial]
      field_simp [hn]

end TauCeti
