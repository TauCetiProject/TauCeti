/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Optimization.FISTA.Basic
import TauCeti.Analysis.Optimization.FISTA.ConstantMomentum

/-!
# Examples of FISTA

The first values of the FISTA momentum, the equality case `t₁ = 1` of its growth bound, and
Nesterov's accelerated gradient method and constant-momentum scheme on the half square with step
size `1`, which reach the minimizer `0` in one step and stay there.
-/

open TauCeti
open scoped Gradient

/-- The second momentum is the golden ratio. -/
example : fistaMomentum 2 = (1 + √5) / 2 := by
  rw [fistaMomentum_succ, fistaMomentum_one]
  norm_num

/-- The third momentum. -/
example : fistaMomentum 3 = (1 + √(7 + 2 * √5)) / 2 := by
  have h5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  rw [fistaMomentum_succ, fistaMomentum_succ, fistaMomentum_one]
  congr 3
  norm_num
  linear_combination h5

/-- The growth bound `(k + 1) / 2 ≤ t_k` is an equality at `k = 1`. -/
example : ((1 : ℕ) + 1 : ℝ) / 2 = fistaMomentum 1 := by
  norm_num

/-- On the half square, the gradient step with step size `1` sends every point to the
minimizer `0`, so every iterate of Nesterov's accelerated gradient method after the start is `0`. -/
example (x₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (fista (gradientStep (fun x : ℝ ↦ x ^ 2 / 2) 1) x₀ k).1 = 0 := by
  have hstep (x : ℝ) : gradientStep (fun x : ℝ ↦ x ^ 2 / 2) 1 x = 0 := by
    have h : HasGradientAt (fun x : ℝ ↦ x ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2).hasGradientAt'
    rw [gradientStep_def, h.gradient]
    simp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [fista_succ_fst, hstep]

/-- The half square is `1`-strongly convex and `1`-smooth. With step size `η = 1` and modulus
`μ = 1` the rate factor `1 - √(η * μ)` of Nesterov's constant-momentum scheme is `0`, and indeed
every iterate after the start is the minimizer `0`. -/
example (x₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (fistaConstantMomentum (gradientStep (fun x : ℝ ↦ x ^ 2 / 2) 1)
      ((1 - √(1 * 1)) / (1 + √(1 * 1))) x₀ k).1 = 0 := by
  have hstep (x : ℝ) : gradientStep (fun x : ℝ ↦ x ^ 2 / 2) 1 x = 0 := by
    have h : HasGradientAt (fun x : ℝ ↦ x ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2).hasGradientAt'
    rw [gradientStep_def, h.gradient]
    simp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [fistaConstantMomentum_succ_fst, hstep]
