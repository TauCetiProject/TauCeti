/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.DiagonalQuadratic
public import TauCeti.Analysis.Optimization.FISTA.ConstantMomentum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Algebra.Order.GroupWithZero.Pow
import TauCeti.Analysis.Optimization.FISTA.Basic

/-!
# Examples of FISTA

The first values of the FISTA momentum, the equality case `t₁ = 1` of its growth bound, and
Nesterov's accelerated gradient method and constant-momentum scheme on the half square with step
size `1`, which reach the minimizer `0` in one step and stay there.

For Nesterov's constant-momentum scheme with step size `η = 1 / K` on a `μ`-strongly convex,
`K`-smooth function with `0 < μ ≤ K`, the momentum is `(√κ - 1) / (√κ + 1)` and the rate factor is
`1 - 1 / √κ`, for the condition number `κ = K / μ`. When `κ = 1` the momentum is `0`, the scheme is
gradient descent with step size `1 / μ`, and every iterate after the start is a minimizer.

On the diagonal quadratic `(x₀ ^ 2 + 100 * x₁ ^ 2) / 2`
(`TauCeti.euclideanDiagonalQuadratic ![1, 100]`), with `μ = 1`, `K = 100` and `κ = 100`, the
constant-momentum scheme has momentum `9 / 11` and the rate factor `9 / 10`, against the factor
`1 - 1 / κ = 99 / 100` of gradient descent with the same step size. From the first axis vector, the
objective along gradient descent is exactly `(99 / 100) ^ (2 * k) / 2`, and from step `9` on it is
strictly larger than the objective along the constant-momentum scheme.

## References

* A. Beck, *First-order methods in optimization*, SIAM, 2017, Theorem 10.42.
* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.2.3 with
  the constant step scheme (2.2.22).
-/

open TauCeti
open scoped NNReal Gradient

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

/-! ### The condition number in Nesterov's constant-momentum scheme -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- With the step size `η = 1 / K` and `0 < μ`, `0 < K`, the parameter `√(η * μ)` of the
constant-momentum scheme is `1 / √κ` for the condition number `κ = K / μ`: the momentum is
`(√κ - 1) / (√κ + 1)` and the rate factor is `1 - 1 / √κ`. -/
example {μ K : ℝ} (hμ : 0 < μ) (hK : 0 < K) :
    (1 - √(1 / K * μ)) / (1 + √(1 / K * μ)) = (√(K / μ) - 1) / (√(K / μ) + 1) ∧
      1 - √(1 / K * μ) = 1 - 1 / √(K / μ) := by
  have hs : √(1 / K * μ) = 1 / √(K / μ) := by
    rw [one_div_mul_eq_div, ← one_div_div K μ, Real.sqrt_div' 1 (div_pos hK hμ).le, Real.sqrt_one]
  refine ⟨?_, by rw [hs]⟩
  rw [hs]
  field_simp

/-- When `κ = 1`, that is `K = μ`, the momentum `q` of the constant-momentum scheme with step size
`η = 1 / μ` is `0`, so the scheme is gradient descent with step size `1 / μ`, and its rate factor
`1 - √(η * μ)` is `0`: every iterate after the start minimizes `f`. -/
example [CompleteSpace E] {μ : ℝ≥0} (hμ : 0 < μ) {f : E → ℝ}
    (hs : StrongConvexOn Set.univ (μ : ℝ) f) (hf : LipschitzSmoothWith ℝ μ f) (x₀ : E) {k : ℕ}
    (hk : 1 ≤ k) :
    (1 - √(1 / (μ : ℝ) * μ)) / (1 + √(1 / (μ : ℝ) * μ)) = 0 ∧
      (fistaConstantMomentum (gradientStep f (1 / μ)) 0 x₀ k).1 =
        gradientDescent f (1 / μ) x₀ k ∧
      ∀ u, f (fistaConstantMomentum (gradientStep f (1 / μ)) 0 x₀ k).1 ≤ f u := by
  have hμ' : (μ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hμ.ne'
  have h1 : √(1 / (μ : ℝ) * μ) = 1 := by rw [one_div_mul_cancel hμ', Real.sqrt_one]
  refine ⟨by rw [h1]; norm_num, by rw [fistaConstantMomentum_zero_momentum_fst,
    gradientDescent_def], fun u ↦ ?_⟩
  have h := hs.fistaConstantMomentum_gradientStep_rate hf μ.coe_nonneg
    (one_div_pos.2 (NNReal.coe_pos.2 hμ)) (one_div_mul_cancel hμ').le x₀ u k
  rw [h1, sub_self, div_eq_zero_iff.2 (Or.inl rfl), zero_pow (by omega), zero_mul] at h
  linarith

public section

namespace TauCeti.Examples.FISTA

/-! ### Nesterov's constant-momentum scheme on `(x₀ ^ 2 + 100 * x₁ ^ 2) / 2` -/

/-- `(x₀ ^ 2 + 100 * x₁ ^ 2) / 2` is `1`-strongly convex. -/
theorem strongConvexOn_euclideanDiagonalQuadratic_one_hundred :
    StrongConvexOn Set.univ 1 (euclideanDiagonalQuadratic ![(1 : ℝ), 100]) :=
  strongConvexOn_euclideanDiagonalQuadratic fun i ↦ by fin_cases i <;> norm_num

/-- `(x₀ ^ 2 + 100 * x₁ ^ 2) / 2` is `100`-smooth. -/
theorem lipschitzSmoothWith_euclideanDiagonalQuadratic_one_hundred :
    LipschitzSmoothWith ℝ 100 (euclideanDiagonalQuadratic ![(1 : ℝ), 100]) :=
  lipschitzSmoothWith_euclideanDiagonalQuadratic fun i ↦ by fin_cases i <;> norm_num

/-- On `(x₀ ^ 2 + 100 * x₁ ^ 2) / 2`, with `η = 1 / 100`, the momentum of the constant-momentum
scheme is `9 / 11` and its rate factor is `9 / 10`: the objective after `k` steps is at most
`(9 / 10) ^ k` times `f x₀ + ‖x₀‖ ^ 2 / 2`. -/
theorem euclideanDiagonalQuadratic_fistaConstantMomentum_one_hundred_le
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    euclideanDiagonalQuadratic ![1, 100]
        (fistaConstantMomentum (gradientStep (euclideanDiagonalQuadratic ![1, 100]) (1 / 100))
          (9 / 11) x₀ k).1 ≤
      (9 / 10) ^ k * (euclideanDiagonalQuadratic ![1, 100] x₀ + ‖x₀‖ ^ 2 / 2) := by
  have hs := strongConvexOn_euclideanDiagonalQuadratic_one_hundred
  have h := hs.fistaConstantMomentum_gradientStep_rate
    lipschitzSmoothWith_euclideanDiagonalQuadratic_one_hundred zero_le_one (η := 1 / 100)
    (by norm_num) (by norm_num) x₀ 0 k
  have hsqrt : √(1 / 100 * 1 : ℝ) = 1 / 10 := by
    rw [show (1 / 100 * 1 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt, euclideanDiagonalQuadratic_zero] at h
  norm_num at h
  linarith

/-- On `(x₀ ^ 2 + 100 * x₁ ^ 2) / 2`, gradient descent with step size `1 / K = 1 / 100` has the
rate factor `1 - 1 / κ = 99 / 100`. -/
example (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    euclideanDiagonalQuadratic ![1, 100]
        (gradientDescent (euclideanDiagonalQuadratic ![1, 100]) (1 / 100) x₀ k) ≤
      (99 / 100) ^ k * euclideanDiagonalQuadratic ![1, 100] x₀ := by
  have h := strongConvexOn_euclideanDiagonalQuadratic_one_hundred.apply_gradientDescent_rate
    lipschitzSmoothWith_euclideanDiagonalQuadratic_one_hundred
    (euclideanDiagonalQuadratic_zero_le (fun i ↦ by fin_cases i <;> norm_num)) x₀ k
  rw [euclideanDiagonalQuadratic_zero] at h
  norm_num at h
  linarith

/-- From the first axis vector, gradient descent with step size `1 / 100` on
`(x₀ ^ 2 + 100 * x₁ ^ 2) / 2` multiplies the only nonzero coordinate by `99 / 100` at each step,
so the objective after `k` steps is `(99 / 100) ^ (2 * k) / 2`. -/
theorem euclideanDiagonalQuadratic_gradientDescent_one_hundred_single (k : ℕ) :
    euclideanDiagonalQuadratic ![1, 100]
        (gradientDescent (euclideanDiagonalQuadratic ![1, 100]) (1 / 100)
          (EuclideanSpace.single 0 1) k) =
      (99 / 100) ^ (2 * k) / 2 := by
  rw [gradientDescent_euclideanDiagonalQuadratic, euclideanDiagonalQuadratic_apply,
    Fin.sum_univ_two]
  norm_num
  ring

/-- From the first axis vector and from step `9` on, the objective along Nesterov's
constant-momentum scheme with momentum `9 / 11` is strictly smaller than along gradient descent
with the same step size `1 / 100`. -/
example {k : ℕ} (hk : 9 ≤ k) :
    euclideanDiagonalQuadratic ![1, 100]
        (fistaConstantMomentum (gradientStep (euclideanDiagonalQuadratic ![1, 100]) (1 / 100))
          (9 / 11) (EuclideanSpace.single 0 1) k).1 <
      euclideanDiagonalQuadratic ![1, 100]
        (gradientDescent (euclideanDiagonalQuadratic ![1, 100]) (1 / 100)
          (EuclideanSpace.single 0 1) k) := by
  have h := euclideanDiagonalQuadratic_fistaConstantMomentum_one_hundred_le
    (EuclideanSpace.single 0 1) k
  have h1 : euclideanDiagonalQuadratic ![(1 : ℝ), 100] (EuclideanSpace.single 0 1) = 1 / 2 := by
    simp [euclideanDiagonalQuadratic_apply, Fin.sum_univ_two]
  rw [h1, PiLp.norm_single, norm_one] at h
  rw [euclideanDiagonalQuadratic_gradientDescent_one_hundred_single]
  have hlt := mul_pow_lt_mul_pow_of_le (a := (9 / 10 : ℝ)) (b := (99 / 100) ^ 2) (c := 2) (d := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk (by norm_num)
  rw [pow_mul]
  linarith

end TauCeti.Examples.FISTA

end
