/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.DerivativeBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.ComputeDegree

/-!
# The inequalities of Bernstein and Markov are sharp

The constants `n` and `n²` in the inequalities of Bernstein and Markov cannot be lowered.

* `sin nθ` is bounded by `1` and has derivative `n` at `0`, so Bernstein's inequality for
  trigonometric polynomials is an equality there.
* `T 3 = 4x³ - 3x` is bounded by `1` on `[-1, 1]` and `|T 3′(0)| = 3`, so Bernstein's inequality for
  algebraic polynomials is an equality there.
* `T n` is bounded by `1` on `[-1, 1]` and `T n′(1) = n²`, so Markov's inequality is an equality
  there.

For `x³` both inequalities are strict: `√(1 - x²) · 3x² ≤ 3` and `3x² ≤ 9` on `[-1, 1]`, where the
left-hand sides are at most `2 / √3` and `3`.
-/

public section

namespace TauCeti.Examples.DerivativeBound

open Polynomial Polynomial.Chebyshev Real

/-- Bernstein's inequality for trigonometric polynomials is sharp: a constant `C` with
`|t′| ≤ C M` for all trigonometric polynomials `t` of degree at most `n` with `|t| ≤ M` is at
least `n`, by the case `t = sin nθ`. -/
theorem le_of_forall_abs_deriv_trigPoly_le {n : ℕ} {C : ℝ}
    (hC : ∀ (a b : ℕ → ℝ) (M : ℝ), (∀ θ, |trigPoly n a b θ| ≤ M) →
      ∀ θ, |deriv (trigPoly n a b) θ| ≤ C * M) : (n : ℝ) ≤ C := by
  have ht : trigPoly n 0 (Pi.single n 1) = fun θ ↦ sin (n * θ) := funext fun θ ↦ by
    simp [trigPoly_def, Pi.single_apply]
  have h := hC 0 (Pi.single n 1) 1 (fun θ ↦ by rw [ht]; exact abs_sin_le_one _) 0
  simpa [deriv_trigPoly, trigPoly_def, Pi.single_apply] using h

/-- Bernstein's inequality for `T 3 = 4x³ - 3x` is an equality at `0`. -/
theorem sqrt_one_sub_sq_mul_abs_eval_derivative_T_three :
    √(1 - (0 : ℝ) ^ 2) * |(T ℝ 3).derivative.eval 0| = 3 := by
  rw [T_derivative_eq_U]
  norm_num [U_two]

/-- Markov's inequality is sharp: a constant `C` with `|p′| ≤ C M` on `[-1, 1]` for all polynomials
`p` of degree at most `n` with `|p| ≤ M` on `[-1, 1]` is at least `n²`, by the case `p = T n`. -/
theorem sq_le_of_forall_abs_eval_derivative_le {n : ℕ} {C : ℝ}
    (hC : ∀ (p : ℝ[X]) (M : ℝ), p.natDegree ≤ n → (∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M) →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.derivative.eval x| ≤ C * M) : (n : ℝ) ^ 2 ≤ C := by
  have h := hC (T ℝ n) 1 (by simp [natDegree_T])
    (fun x hx ↦ abs_eval_T_real_le_one n (abs_le.mpr hx)) 1 (by simp)
  simpa [derivative_T_eval_one] using h

/-- Both inequalities for `x³`: `√(1 - x²) · 3x² ≤ 3` and `3x² ≤ 9` on `[-1, 1]`. -/
theorem abs_eval_derivative_X_pow_three_le {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    √(1 - x ^ 2) * (3 * x ^ 2) ≤ 3 ∧ 3 * x ^ 2 ≤ 9 := by
  have hbound : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |(X ^ 3 : ℝ[X]).eval y| ≤ 1 := fun y hy ↦ by
    rw [eval_pow, eval_X, abs_pow]
    exact pow_le_one₀ (abs_nonneg y) (abs_le.mpr hy)
  have hdeg : (X ^ 3 : ℝ[X]).natDegree ≤ 3 := by compute_degree
  have hderiv : |(derivative (X ^ 3 : ℝ[X])).eval x| = 3 * x ^ 2 := by
    rw [derivative_X_pow]
    simp
  have h₁ := sqrt_one_sub_sq_mul_abs_eval_derivative_le hdeg hbound x
  have h₂ := abs_eval_derivative_le_sq_mul hdeg hbound hx
  rw [hderiv] at h₁ h₂
  constructor <;> norm_num at h₁ h₂ ⊢ <;> assumption

end TauCeti.Examples.DerivativeBound
