/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Roots
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.ComputeDegree
import TauCeti.Analysis.Polynomial.InterpolationError
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Interpolation
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Nodal
import TauCeti.LinearAlgebra.Lagrange

/-!
# Examples of the Lagrange interpolation error

Cauchy's formula `TauCeti.exists_sub_eval_interpolate_eq` writes the error of interpolating `f`
at `N` distinct nodes as `f⁽ᴺ⁾(ξ) / N!` times the node polynomial. Two examples follow.

* Interpolating `x ↦ x ^ 2` at `0` and `1` gives the line `x ↦ x`, with error `x (x - 1)`. The
  second derivative is the constant `2`, so the formula holds with every `ξ ∈ [0, 1]`.
* Interpolating `exp` at the `n + 1` Chebyshev points `chebyshevRoot (n + 1) i`, `i ≤ n`, errs
  at `x ∈ [-1, 1]` by `exp ξ · T (n + 1) (x) / (2 ^ n (n + 1)!)` for some `ξ ∈ [-1, 1]`. On
  `[-1, 1]` the error is at most `e / (2 ^ n (n + 1)!)`, the bound of
  `TauCeti.abs_sub_eval_interpolate_chebyshevRoot_le` with `M = e`. At `x = 1` it is at least
  `e⁻¹ / (2 ^ n (n + 1)!)`, so that bound is within a factor `e²` of the largest error.
  For two and three points the interpolants are written out:
  `cosh (√2 / 2) + √2 sinh (√2 / 2) x` at the points `±√2 / 2`, and
  `1 + (2 / √3) sinh (√3 / 2) x + (4 / 3) (cosh (√3 / 2) - 1) x²` at the points `±√3 / 2`, `0`.
  For three points the largest error lies between `0.0153` and `0.1133`. Numerically it is
  `0.0565`, attained at `x = 1`.
-/

public section

namespace TauCeti.Examples.InterpolationError

open Polynomial Polynomial.Chebyshev Set Real
open scoped Nat

/-! ### Interpolating `x ↦ x ^ 2` at `0` and `1` -/

/-- Interpolating `x ↦ x ^ 2` at the nodes `0` and `1` gives the line `x ↦ x`. -/
theorem interpolate_sq_zero_one :
    Lagrange.interpolate ({0, 1} : Finset ℝ) id (fun x ↦ x ^ 2) = X := by
  have h := Lagrange.interpolate_pow_card (s := ({0, 1} : Finset ℝ)) (injOn_id _)
  rw [Finset.card_pair zero_ne_one] at h
  refine h.trans ?_
  rw [Lagrange.nodal, Finset.prod_pair zero_ne_one]
  simp only [id, map_zero, map_one, sub_zero]
  ring

/-- Interpolating `x ↦ x ^ 2` at the nodes `0` and `1` errs at `x` by `x (x - 1)`. -/
theorem sq_sub_eval_interpolate_zero_one (x : ℝ) :
    x ^ 2 - (Lagrange.interpolate ({0, 1} : Finset ℝ) id (fun x ↦ x ^ 2)).eval x =
      x * (x - 1) := by
  rw [interpolate_sq_zero_one, eval_X]
  ring

/-- Cauchy's formula for `x ↦ x ^ 2` at the nodes `0` and `1` holds with every `ξ ∈ [0, 1]`:
the second derivative is the constant `2`, and `2 / 2! = 1`. -/
example (x : ℝ) {ξ : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    x ^ 2 - (Lagrange.interpolate ({0, 1} : Finset ℝ) id (fun x ↦ x ^ 2)).eval x =
      iteratedDerivWithin 2 (· ^ 2) (Icc 0 1) ξ / (2 ! : ℝ) *
        (Lagrange.nodal ({0, 1} : Finset ℝ) id).eval x := by
  rw [sq_sub_eval_interpolate_zero_one, iteratedDerivWithin_pow hξ (uniqueDiffOn_Icc one_pos),
    Lagrange.eval_nodal, Finset.prod_pair zero_ne_one]
  norm_num

/-! ### Interpolating `exp` at the Chebyshev points -/

/-- **Cauchy's formula for `exp` at the Chebyshev points.** At `x ∈ [-1, 1]`, interpolating
`exp` at the `n + 1` Chebyshev points `chebyshevRoot (n + 1) i`, `i ≤ n`, errs by
`exp ξ · T (n + 1) (x) / (2 ^ n (n + 1)!)` for some `ξ ∈ [-1, 1]`. -/
theorem exists_exp_sub_eval_interpolate_chebyshevRoot_eq (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∃ ξ ∈ Icc (-1 : ℝ) 1,
      exp x - (Lagrange.interpolate (Finset.range (n + 1)) (chebyshevRoot (n + 1))
          (fun i ↦ exp (chebyshevRoot (n + 1) i))).eval x =
        exp ξ * (T ℝ ((n : ℤ) + 1)).eval x / (2 ^ n * ((n + 1)! : ℝ)) := by
  obtain ⟨ξ, hξ, h⟩ := exists_sub_eval_interpolate_eq (s := Finset.range (n + 1))
    (v := chebyshevRoot (n + 1)) contDiff_exp.contDiffOn (chebyshevRoot_injOn (n + 1))
    (fun i _ ↦ chebyshevRoot_mem_Icc _ _) hx
  refine ⟨ξ, hξ, ?_⟩
  rw [Finset.card_range,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (neg_lt_self one_pos))
      contDiff_exp.contDiffAt hξ, iteratedDeriv_eq_iterate, iter_deriv_exp, nodal_chebyshevRoot,
    eval_mul, eval_C, Function.comp_def] at h
  rw [h]
  ring

/-- On `[-1, 1]`, interpolating `exp` at the `n + 1` Chebyshev points `chebyshevRoot (n + 1) i`,
`i ≤ n`, errs by at most `e / (2 ^ n (n + 1)!)`. -/
theorem abs_exp_sub_eval_interpolate_chebyshevRoot_le (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    |exp x - (Lagrange.interpolate (Finset.range (n + 1)) (chebyshevRoot (n + 1))
        (fun i ↦ exp (chebyshevRoot (n + 1) i))).eval x| ≤
      exp 1 / (2 ^ n * ((n + 1)! : ℝ)) := by
  refine abs_sub_eval_interpolate_chebyshevRoot_le n contDiff_exp.contDiffOn (fun y hy ↦ ?_) hx
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (neg_lt_self one_pos))
    contDiff_exp.contDiffAt hy, iteratedDeriv_eq_iterate, iter_deriv_exp, abs_exp]
  exact exp_le_exp.mpr hy.2

/-- At `x = 1`, interpolating `exp` at the `n + 1` Chebyshev points `chebyshevRoot (n + 1) i`,
`i ≤ n`, errs by at least `e⁻¹ / (2 ^ n (n + 1)!)`. So the bound
`TauCeti.Examples.InterpolationError.abs_exp_sub_eval_interpolate_chebyshevRoot_le` is within a
factor `e²` of the largest error on `[-1, 1]`. -/
theorem exp_neg_one_div_le_exp_one_sub_eval_interpolate_chebyshevRoot (n : ℕ) :
    exp (-1) / (2 ^ n * ((n + 1)! : ℝ)) ≤
      exp 1 - (Lagrange.interpolate (Finset.range (n + 1)) (chebyshevRoot (n + 1))
        (fun i ↦ exp (chebyshevRoot (n + 1) i))).eval 1 := by
  obtain ⟨ξ, hξ, h⟩ := exists_exp_sub_eval_interpolate_chebyshevRoot_eq n
    (right_mem_Icc.mpr (neg_le_self zero_le_one))
  rw [h, T_eval_one, mul_one]
  gcongr
  exact hξ.1

/-- The interpolant of `exp` at the two Chebyshev points `±√2 / 2` is
`cosh (√2 / 2) + √2 sinh (√2 / 2) x`. -/
theorem interpolate_exp_chebyshevRoot_two :
    Lagrange.interpolate (Finset.range 2) (chebyshevRoot 2) (fun i ↦ exp (chebyshevRoot 2 i)) =
      C (cosh (√2 / 2)) + C (√2 * sinh (√2 / 2)) * X := by
  have h0 : chebyshevRoot 2 0 = √2 / 2 := by
    rw [chebyshevRoot_def, ← cos_pi_div_four]
    congr 1
    push_cast
    ring
  have h1 := chebyshevRoot_sub_one_sub (n := 2) (i := 0) two_pos
  rw [h0] at h1
  have h2 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  refine (Lagrange.eq_interpolate_of_eval_eq _ (chebyshevRoot_injOn 2) ?_ fun i hi ↦ ?_).symm
  · rw [Finset.card_range]
    refine (degree_le_of_natDegree_le ?_).trans_lt (by exact_mod_cast one_lt_two)
    compute_degree!
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hi; omega
    · rw [h0, ← cosh_add_sinh]
      simp only [eval_add, eval_mul, eval_C, eval_X]
      linear_combination sinh (√2 / 2) / 2 * h2
    · rw [h1, ← cosh_sub_sinh]
      simp only [eval_add, eval_mul, eval_C, eval_X]
      linear_combination -(sinh (√2 / 2) / 2) * h2

/-- The interpolant of `exp` at the three Chebyshev points `±√3 / 2` and `0` is
`1 + (2 / √3) sinh (√3 / 2) x + (4 / 3) (cosh (√3 / 2) - 1) x²`. -/
theorem interpolate_exp_chebyshevRoot_three :
    Lagrange.interpolate (Finset.range 3) (chebyshevRoot 3) (fun i ↦ exp (chebyshevRoot 3 i)) =
      C 1 + C (2 / √3 * sinh (√3 / 2)) * X + C (4 / 3 * (cosh (√3 / 2) - 1)) * X ^ 2 := by
  have h0 : chebyshevRoot 3 0 = √3 / 2 := by
    rw [chebyshevRoot_def, ← cos_pi_div_six]
    congr 1
    push_cast
    ring
  have h1 : chebyshevRoot 3 1 = 0 := by
    rw [chebyshevRoot_def, ← cos_pi_div_two]
    congr 1
    push_cast
    ring
  have h2 := chebyshevRoot_sub_one_sub (n := 3) (i := 0) three_pos
  rw [h0] at h2
  have h3' : √3 ^ 2 = 3 := sq_sqrt zero_le_three
  refine (Lagrange.eq_interpolate_of_eval_eq _ (chebyshevRoot_injOn 3) ?_ fun i hi ↦ ?_).symm
  · rw [Finset.card_range]
    refine (degree_le_of_natDegree_le ?_).trans_lt (by exact_mod_cast Nat.lt_succ_self 2)
    compute_degree!
  · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    · rw [h0, ← cosh_add_sinh]
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
      rw [div_pow, h3']
      field_simp
      ring
    · rw [h1]
      simp
    · rw [h2, ← cosh_sub_sinh]
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
      rw [neg_sq, div_pow, h3']
      field_simp
      ring

/-- Interpolating `exp` at the two Chebyshev points `±√2 / 2` errs by at most `e / 4` on
`[-1, 1]`, and by at least `e⁻¹ / 4` at `x = 1`. -/
example :
    (∀ x ∈ Icc (-1 : ℝ) 1, |exp x - (cosh (√2 / 2) + √2 * sinh (√2 / 2) * x)| ≤ exp 1 / 4) ∧
      exp (-1) / 4 ≤ exp 1 - (cosh (√2 / 2) + √2 * sinh (√2 / 2)) := by
  have h := interpolate_exp_chebyshevRoot_two
  constructor
  · intro x hx
    have := abs_exp_sub_eval_interpolate_chebyshevRoot_le 1 hx
    rw [h] at this
    simp only [eval_add, eval_mul, eval_C, eval_X] at this
    exact this.trans_eq (by norm_num [Nat.factorial])
  · have := exp_neg_one_div_le_exp_one_sub_eval_interpolate_chebyshevRoot 1
    rw [h] at this
    simp only [eval_add, eval_mul, eval_C, eval_X] at this
    norm_num at this
    linarith

/-- Interpolating `exp` at the three Chebyshev points `±√3 / 2` and `0` errs by at most `e / 24`
on `[-1, 1]`, and by at least `e⁻¹ / 24` at `x = 1`. -/
example :
    (∀ x ∈ Icc (-1 : ℝ) 1, |exp x - (1 + 2 / √3 * sinh (√3 / 2) * x +
        4 / 3 * (cosh (√3 / 2) - 1) * x ^ 2)| ≤ exp 1 / 24) ∧
      exp (-1) / 24 ≤ exp 1 - (1 + 2 / √3 * sinh (√3 / 2) + 4 / 3 * (cosh (√3 / 2) - 1)) := by
  have h := interpolate_exp_chebyshevRoot_three
  constructor
  · intro x hx
    have := abs_exp_sub_eval_interpolate_chebyshevRoot_le 2 hx
    rw [h] at this
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at this
    exact this.trans_eq (by norm_num [Nat.factorial])
  · have := exp_neg_one_div_le_exp_one_sub_eval_interpolate_chebyshevRoot 2
    rw [h] at this
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at this
    norm_num [Nat.factorial] at this
    linarith

/-- The constants `e⁻¹ / 24` and `e / 24` of the previous example lie above `0.0153` and below
`0.1133`. With that example, the largest error of interpolating `exp` at the three Chebyshev
points on `[-1, 1]` therefore lies between `0.0153` and `0.1133`. -/
example : 0.0153 < exp (-1) / 24 ∧ exp 1 / 24 < 0.1133 := by
  rw [exp_neg]
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_inv_comm₀ (by norm_num) (exp_pos 1)]
    linarith [exp_one_lt_d9]
  · linarith [exp_one_lt_d9]

/-- For six Chebyshev points the error of interpolating `exp` on `[-1, 1]` is below
`1.18 · 10⁻⁴`. -/
example {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |exp x - (Lagrange.interpolate (Finset.range 6) (chebyshevRoot 6)
        (fun i ↦ exp (chebyshevRoot 6 i))).eval x| < 1.18e-4 := by
  refine (abs_exp_sub_eval_interpolate_chebyshevRoot_le 5 hx).trans_lt ?_
  norm_num [Nat.factorial]
  linarith [exp_one_lt_d9]

end TauCeti.Examples.InterpolationError
