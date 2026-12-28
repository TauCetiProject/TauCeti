/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.HeavyBall
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum.RealSqrt
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Examples: the heavy-ball method on quadratic functions

This file tests the constants of Polyak's rate `TauCeti.heavyBall_quadratic_rate` for the
heavy-ball method on `f x = ⟪A x, x⟫ / 2 - ⟪b, x⟫`, with `μ ‖v‖² ≤ ⟪A v, v⟫ ≤ K ‖v‖²`, step size
`α = 4 / (√K + √μ)²` and momentum `β = q²`, `q = (√K - √μ) / (√K + √μ)`.

* **Condition number one.** When `μ = K`, the momentum is `0` and the step size is `1 / μ`, and
  every iterate after the start is the minimizer.
* **The diagonal operator `diag (1, 100)`.** The rate factor is `q = 9 / 11`. Gradient descent with
  its best step size `2 / (μ + K) = 2 / 101` contracts the error by exactly
  `(κ - 1) / (κ + 1) = 99 / 101` at each step, and from some step on the heavy-ball bound
  `2 (k + 1) (9 / 11) ^ k ‖x₀ - x⋆‖` lies below the error of gradient descent.
* **The diagonal operator `diag (1, 4)`.** Here `q = 1 / 3`. In each coordinate the error obeys a
  second-order linear recursion whose characteristic polynomial has the double root `1 / 3` (for
  the eigenvalue `1`) or `-1 / 3` (for the eigenvalue `4`). The errors are computed exactly, and
  they are at least `2 / 3 (k + 1) 3 ^ (-k) ‖x₀ - x⋆‖`, so the factor `k + 1` of the rate cannot
  be dropped and the rate is attained up to the constant.

The diagonal operators are `Matrix.toEuclideanCLM (Matrix.diagonal d)` on `EuclideanSpace ℝ ι`.
In each coordinate `i`, the heavy-ball errors are `u k` times the initial error, where `u` is the
scalar solution of the recursion `u (k + 2) = (1 + β - α d i) u (k + 1) - β u k` with `u 0 = 1`
and `u 1 = 1 - α d i` (`TauCeti.Examples.HeavyBall.heavyBall_diagonal_sub_apply`).

All declarations are in the namespace `TauCeti.Examples.HeavyBall`.

## References

* B. T. Polyak, *Introduction to optimization*, Optimization Software, 1987, §3.2.1, Theorem 1.
* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.1.15.
-/

public section

open Filter Topology
open scoped InnerProductSpace Gradient

namespace TauCeti.Examples.HeavyBall

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Diagonal operators -/

/-- **The heavy-ball method on a diagonal quadratic, coordinate by coordinate.** Let `f` be the
quadratic function of the diagonal operator `A = diag d`, with `A x⋆ = b`. If `u` solves the scalar
recursion `u (k + 2) = (1 + β - α d i) u (k + 1) - β u k` with `u 0 = 1` and `u 1 = 1 - α d i`,
then the `i`-th coordinate of the heavy-ball error `x k - x⋆` is `u k` times that of `x₀ - x⋆`. -/
theorem heavyBall_diagonal_sub_apply {d : ι → ℝ} {b xstar : EuclideanSpace ℝ ι}
    (hstar : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) xstar = b) {α β : ℝ}
    (x₀ : EuclideanSpace ℝ ι) (i : ι) {u : ℕ → ℝ} (h₀ : u 0 = 1) (h₁ : u 1 = 1 - α * d i)
    (h₂ : ∀ k, u (k + 2) = (1 + β - α * d i) * u (k + 1) - β * u k) (k : ℕ) :
    (heavyBall (fun x ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) x, x⟫_ℝ / 2 -
        ⟪b, x⟫_ℝ) α β x₀ k - xstar) i = u k * (x₀ - xstar) i := by
  have hgrad (x : EuclideanSpace ℝ ι) (j : ι) :
      gradientStep (fun x ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) x, x⟫_ℝ / 2 -
        ⟪b, x⟫_ℝ) α x j = x j - α * (d j * x j - d j * xstar j) := by
    rw [gradientStep_def, LinearMap.IsSymmetric.gradient_inner_apply_self_div_two_sub_inner
      (Matrix.isSymmetric_toEuclideanCLM_diagonal d), ← hstar]
    simp [Matrix.mulVec_diagonal]
  induction k using Nat.twoStepInduction with
  | zero => simp [h₀]
  | one =>
    rw [heavyBall_one, PiLp.sub_apply, hgrad, h₁, PiLp.sub_apply]
    ring
  | more k e₀ e₁ =>
    simp only [PiLp.sub_apply] at e₀ e₁ ⊢
    rw [heavyBall_add_two, PiLp.add_apply, hgrad, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      h₂]
    linear_combination (1 + β - α * d i) * e₁ - β * e₀

/-- Polyak's rate `TauCeti.heavyBall_quadratic_rate` for a real diagonal operator whose entries
lie between `μ` and `K`. -/
private theorem norm_heavyBall_diagonal_sub_le {d : ι → ℝ} {μ K : ℝ} (hμ : 0 < μ)
    (hlow : ∀ i, μ ≤ d i) (hup : ∀ i, d i ≤ K) {b xstar : EuclideanSpace ℝ ι}
    (hstar : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) xstar = b)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    ‖heavyBall (fun x ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) x, x⟫_ℝ / 2 -
        ⟪b, x⟫_ℝ) (4 / (√K + √μ) ^ 2) (((√K - √μ) / (√K + √μ)) ^ 2) x₀ k - xstar‖ ≤
      2 * (k + 1) * ((√K - √μ) / (√K + √μ)) ^ k * ‖x₀ - xstar‖ :=
  heavyBall_quadratic_rate (Matrix.isSymmetric_toEuclideanCLM_diagonal d) hμ
    (Matrix.mul_norm_sq_le_inner_toEuclideanCLM_diagonal hlow)
    (Matrix.inner_toEuclideanCLM_diagonal_le_mul_norm_sq hup) hstar x₀ k

/-! ### Condition number one -/

/-- When `μ = K`, Polyak's parameters are the step size `1 / μ` and the momentum `0`, and every
iterate after the start is the minimizer. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : E →L[ℝ] E} {b xstar : E} {μ : ℝ} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (hμ : 0 < μ)
    (hlow : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ) (hup : ∀ v, ⟪A v, v⟫_ℝ ≤ μ * ‖v‖ ^ 2)
    (hstar : A xstar = b) (x₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    heavyBall (fun x ↦ ⟪A x, x⟫_ℝ / 2 - ⟪b, x⟫_ℝ) (1 / μ) 0 x₀ k = xstar := by
  have h := heavyBall_quadratic_rate hA hμ hlow hup hstar x₀ k
  have hα : 4 / (√μ + √μ) ^ 2 = 1 / μ := by
    rw [← two_mul, mul_pow, Real.sq_sqrt hμ.le]
    field_simp
    norm_num
  rw [hα, sub_self, zero_div] at h
  simpa [zero_pow (show k ≠ 0 by omega), sub_eq_zero] using h

/-! ### The diagonal operator `diag (1, 100)` -/

/-- With `μ = 1` and `K = 100`, Polyak's parameters are the step size `4 / 121` and the momentum
`81 / 121`, and the rate factor is `q = 9 / 11`: the error after `k` steps is at most
`2 (k + 1) (9 / 11) ^ k ‖x₀ - x⋆‖`. -/
theorem norm_heavyBall_diagonal_one_hundred_sub_le {b xstar : EuclideanSpace ℝ (Fin 2)}
    (hstar : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, 100]) xstar = b)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ‖heavyBall (fun x ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, 100]) x, x⟫_ℝ / 2 -
        ⟪b, x⟫_ℝ) (4 / 121) (81 / 121) x₀ k - xstar‖ ≤
      2 * (k + 1) * (9 / 11) ^ k * ‖x₀ - xstar‖ := by
  have h10 : √(100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  convert norm_heavyBall_diagonal_sub_le (μ := 1) (K := 100) one_pos
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num) hstar x₀ k
    using 3 <;> norm_num [h10]

/-- Gradient descent on `diag (1, 100)` with its best step size `2 / (μ + K) = 2 / 101` multiplies
the two coordinates of the error by `99 / 101` and `-99 / 101`, so its error is exactly
`((κ - 1) / (κ + 1)) ^ k = (99 / 101) ^ k` times the initial error. -/
theorem norm_gradientDescent_diagonal_one_hundred_sub {b xstar : EuclideanSpace ℝ (Fin 2)}
    (hstar : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, 100]) xstar = b)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ‖gradientDescent (fun x ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, 100]) x,
        x⟫_ℝ / 2 - ⟪b, x⟫_ℝ) (2 / 101) x₀ k - xstar‖ = (99 / 101) ^ k * ‖x₀ - xstar‖ := by
  rw [← heavyBall_zero_momentum]
  have h₀ := heavyBall_diagonal_sub_apply hstar (α := 2 / 101) (β := 0) x₀ 0
    (u := fun k ↦ (99 / 101 : ℝ) ^ k) (by simp) (by norm_num)
    (fun k ↦ by norm_num [pow_succ]; ring) k
  have h₁ := heavyBall_diagonal_sub_apply hstar (α := 2 / 101) (β := 0) x₀ 1
    (u := fun k ↦ (-(99 / 101) : ℝ) ^ k) (by simp) (by norm_num)
    (fun k ↦ by norm_num [pow_succ]; ring) k
  rw [← norm_smul_of_nonneg (by positivity)]
  refine PiLp.norm_eq_of_forall_norm_eq (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [h₀]
    simp [norm_mul]
  · rw [h₁]
    simp [norm_mul]

/-- From some step on, the heavy-ball method with Polyak's parameters on `diag (1, 100)` is at
least as close to the minimizer as gradient descent with its best step size, whatever the starting
point: the heavy-ball factor `9 / 11` beats the gradient descent factor `99 / 101`. -/
example {b xstar : EuclideanSpace ℝ (Fin 2)}
    (hstar : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, 100]) xstar = b) :
    ∀ᶠ k in atTop, ∀ x₀ : EuclideanSpace ℝ (Fin 2),
      ‖heavyBall (fun x ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, 100]) x,
          x⟫_ℝ / 2 - ⟪b, x⟫_ℝ) (4 / 121) (81 / 121) x₀ k - xstar‖ ≤
        ‖gradientDescent (fun x ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, 100]) x,
          x⟫_ℝ / 2 - ⟪b, x⟫_ℝ) (2 / 101) x₀ k - xstar‖ := by
  -- `9 / 11 = (101 / 121) * (99 / 101)`, and `2 (k + 1) (101 / 121) ^ k → 0`.
  have hlim : Tendsto (fun k : ℕ ↦ 2 * ((k + 1) * (101 / 121 : ℝ) ^ k)) atTop (𝓝 0) := by
    simpa using (TauCeti.tendsto_add_pow_mul_pow_of_norm_lt_one 1 1 (r := (101 / 121 : ℝ))
      (by norm_num)).const_mul 2
  filter_upwards [hlim.eventually (Iic_mem_nhds one_pos)] with k hk x₀
  rw [norm_gradientDescent_diagonal_one_hundred_sub hstar]
  refine (norm_heavyBall_diagonal_one_hundred_sub_le hstar x₀ k).trans ?_
  rw [show (9 / 11 : ℝ) = 101 / 121 * (99 / 101) by norm_num, mul_pow]
  have h := mul_le_mul_of_nonneg_right (hk : 2 * ((k + 1) * (101 / 121 : ℝ) ^ k) ≤ 1)
    (by positivity : 0 ≤ (99 / 101 : ℝ) ^ k * ‖x₀ - xstar‖)
  linear_combination h

/-! ### The diagonal operator `diag (1, 4)` -/

/-- For `μ = 1` and `K = 4`, Polyak's parameters are the step size `4 / 9` and the momentum
`1 / 9`. The eigenvalue `1` gives the scalar recursion `u (k + 2) = 2 / 3 u (k + 1) - 1 / 9 u k`,
whose characteristic polynomial has the double root `1 / 3`. -/
example (r : ℝ) : r ^ 2 - (1 + 1 / 9 - 4 / 9 * 1) * r + 1 / 9 = (r - 1 / 3) ^ 2 := by
  ring

/-- The eigenvalue `4` gives the scalar recursion `u (k + 2) = -2 / 3 u (k + 1) - 1 / 9 u k`, whose
characteristic polynomial has the double root `-1 / 3`. -/
example (r : ℝ) : r ^ 2 - (1 + 1 / 9 - 4 / 9 * 4) * r + 1 / 9 = (r + 1 / 3) ^ 2 := by
  ring

/-- **The heavy-ball errors on `diag (1, 4)`.** With Polyak's parameters, the error after `k` steps
has coordinates `(1 + 2 k / 3) (1 / 3) ^ k` and `(1 + 4 k / 3) (-1 / 3) ^ k` times those of the
initial error: the solutions of the two scalar recursions with a double characteristic root. -/
theorem heavyBall_diagonal_one_four_sub {b xstar : EuclideanSpace ℝ (Fin 2)}
    (hstar : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, 4]) xstar = b)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    heavyBall (fun x ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, 4]) x, x⟫_ℝ / 2 -
        ⟪b, x⟫_ℝ) (4 / 9) (1 / 9) x₀ k - xstar =
      !₂[(1 + 2 * k / 3) * (1 / 3) ^ k * (x₀ - xstar) 0,
        (1 + 4 * k / 3) * (-(1 / 3)) ^ k * (x₀ - xstar) 1] := by
  ext i
  fin_cases i
  · simpa using heavyBall_diagonal_sub_apply hstar x₀ 0
      (u := fun k : ℕ ↦ (1 + 2 * k / 3) * (1 / 3 : ℝ) ^ k) (by simp) (by norm_num)
      (fun k ↦ by push_cast; ring) k
  · simpa using heavyBall_diagonal_sub_apply hstar x₀ 1
      (u := fun k : ℕ ↦ (1 + 4 * k / 3) * (-(1 / 3) : ℝ) ^ k) (by simp) (by norm_num)
      (fun k ↦ by push_cast; ring) k

/-- On `diag (1, 4)` the rate factor is `q = 1 / 3`. -/
example {b xstar : EuclideanSpace ℝ (Fin 2)}
    (hstar : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, 4]) xstar = b)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ‖heavyBall (fun x ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, 4]) x, x⟫_ℝ / 2 -
        ⟪b, x⟫_ℝ) (4 / 9) (1 / 9) x₀ k - xstar‖ ≤ 2 * (k + 1) * (1 / 3) ^ k * ‖x₀ - xstar‖ := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  convert norm_heavyBall_diagonal_sub_le (μ := 1) (K := 4) one_pos
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num) hstar x₀ k
    using 3 <;> norm_num [h4]

/-- On `diag (1, 4)` the rate `2 (k + 1) (1 / 3) ^ k` is attained up to the constant: the error
after `k` steps is at least `2 / 3 (k + 1) (1 / 3) ^ k` times the initial error, for every
starting point. -/
example {b xstar : EuclideanSpace ℝ (Fin 2)}
    (hstar : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, 4]) xstar = b)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    2 / 3 * (k + 1) * (1 / 3) ^ k * ‖x₀ - xstar‖ ≤
      ‖heavyBall (fun x ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, 4]) x,
        x⟫_ℝ / 2 - ⟪b, x⟫_ℝ) (4 / 9) (1 / 9) x₀ k - xstar‖ := by
  rw [← norm_smul_of_nonneg (by positivity), heavyBall_diagonal_one_four_sub hstar]
  have hc : (0 : ℝ) ≤ 2 / 3 * (k + 1) * (1 / 3) ^ k := by positivity
  refine PiLp.norm_mono (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · -- The first coordinate: `2 / 3 (k + 1) ≤ 1 + 2 k / 3`.
    have h₀ : 2 / 3 * ((k : ℝ) + 1) ≤ 1 + 2 * k / 3 := by
      linarith [k.cast_nonneg (α := ℝ)]
    have e₀ : ‖(1 + 2 * k / 3) * (1 / 3 : ℝ) ^ k‖ = (1 + 2 * k / 3) * (1 / 3) ^ k :=
      Real.norm_of_nonneg (by positivity)
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    rw [norm_mul _ ((x₀ - xstar) 0), norm_mul _ ((x₀ - xstar) 0), e₀, Real.norm_of_nonneg hc]
    gcongr
  · -- The second coordinate: `2 / 3 (k + 1) ≤ 1 + 4 k / 3`.
    have h₁ : 2 / 3 * ((k : ℝ) + 1) ≤ 1 + 4 * k / 3 := by
      linarith [k.cast_nonneg (α := ℝ)]
    have e₁ : ‖(1 + 4 * k / 3) * (-(1 / 3) : ℝ) ^ k‖ = (1 + 4 * k / 3) * (1 / 3) ^ k := by
      rw [norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [norm_mul _ ((x₀ - xstar) 1), norm_mul _ ((x₀ - xstar) 1), e₁, Real.norm_of_nonneg hc]
    gcongr

end TauCeti.Examples.HeavyBall
