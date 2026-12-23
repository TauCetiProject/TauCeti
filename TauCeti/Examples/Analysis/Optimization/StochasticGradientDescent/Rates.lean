/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Optimization.ConvexSmooth
import TauCeti.Analysis.Optimization.GradientDescent.StrongConvex
import TauCeti.Analysis.Optimization.StochasticGradientDescent

/-!
# Checks of the expected rates of stochastic gradient descent

Gradient descent with step sizes `η n` is stochastic gradient descent with variance bound `σ = 0`
on any probability space (`TauCeti.IsSGD.of_deterministic`), here the one-point space. The
expected rates of stochastic gradient descent therefore specialize to deterministic rates of
gradient descent, which these examples compare with the rates proved directly.

* **Nonconvex.** With `σ = 0` the rate `TauCeti.sgd_nonconvex_rate` bounds the average squared
  gradient norm by `2 * (f x₀ - m) / (η * N)`. Multiplied by `N` this is the bound
  `∑_{n < N} ‖∇ f (x n)‖ ^ 2 ≤ 2 * (f x₀ - m) / η` of
  `TauCeti.gradientDescent_sum_norm_gradient_sq_le`.
* **Strongly convex, constant step.** With `σ = 0` the rate
  `TauCeti.sgd_strongConvex_constant_rate` loses its residual term and gives
  `‖x n - xstar‖ ^ 2 ≤ (1 - η * μ) ^ n * ‖x₀ - xstar‖ ^ 2`. The direct rate
  `TauCeti.gradientDescent_strongConvex_rate` has the factor `1 - 2 * η * μ * K / (μ + K)`, which
  is at most `1 - η * μ` and strictly smaller when `0 < η` and `0 < μ < K`. So the stochastic rate
  at `σ = 0` is the deterministic one with a weaker factor.
* **Strongly convex, decreasing steps.** At `n = 0` the rate `TauCeti.sgd_strongConvex_rate` from
  a deterministic start `x₀` reads `‖x₀ - xstar‖ ^ 2 ≤ n₀ * ‖x₀ - xstar‖ ^ 2 / n₀` whenever
  `4 * σ ^ 2 / μ ^ 2 ≤ n₀ * ‖x₀ - xstar‖ ^ 2`, for instance when `σ = 0`, and this is an
  equality: on a nontrivial space `μ ≤ K`, so the hypothesis `2 * K / μ ≤ n₀` forces `2 ≤ n₀`.

## References

* S. Ghadimi and G. Lan, *Stochastic first- and zeroth-order methods for nonconvex stochastic
  programming*, SIAM J. Optim. 23 (2013), 2341–2368, Theorem 2.1.
* L. Bottou, F. E. Curtis and J. Nocedal, *Optimization methods for large-scale machine learning*,
  SIAM Rev. 60 (2018), 223–311, Theorems 4.6 and 4.7.
* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.1.15.
-/

open Finset MeasureTheory
open scoped Gradient NNReal

namespace TauCeti.Examples.StochasticGradientDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {K : ℝ≥0} {m η μ σ : ℝ} {xstar : E}

/-! ### Variance zero: nonconvex functions -/

/-- With `σ = 0`, the nonconvex rate of stochastic gradient descent bounds the average squared
gradient norm along gradient descent by `2 * (f x₀ - m) / (η * N)`. -/
example (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y) (hη : 0 < η) (hηK : η * K ≤ 1)
    (x₀ : E) (N : ℕ) :
    (1 / N : ℝ) * ∑ n ∈ range N, ‖∇ f (gradientDescent f η x₀ n)‖ ^ 2 ≤
      2 * (f x₀ - m) / (η * N) := by
  have h : IsSGD (⊥ : Filtration ℕ _) (Measure.dirac ()) f (fun _ ↦ η) 0
      (fun n (_ : Unit) ↦ gradientDescent f η x₀ n) fun n _ ↦ ∇ f (gradientDescent f η x₀ n) :=
    .of_deterministic fun n ↦ by rw [gradientDescent_succ, gradientStep_def]
  simpa using sgd_nonconvex_rate h hf hm hη hηK
    (by rw [gradientDescent_zero]; exact memLp_const x₀) N

/-- With `σ = 0`, the nonconvex rate of stochastic gradient descent, multiplied by the number of
steps `N`, is the summed gradient bound of gradient descent,
`∑_{n < N} ‖∇ f (x n)‖ ^ 2 ≤ 2 * (f x₀ - m) / η`, which is
`TauCeti.gradientDescent_sum_norm_gradient_sq_le`. -/
example (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y) (hη : 0 < η) (hηK : η * K ≤ 1)
    (x₀ : E) (N : ℕ) :
    ∑ n ∈ range N, ‖∇ f (gradientDescent f η x₀ n)‖ ^ 2 ≤ 2 * (f x₀ - m) / η := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa using div_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (hm x₀))) hη.le
  have h : IsSGD (⊥ : Filtration ℕ _) (Measure.dirac ()) f (fun _ ↦ η) 0
      (fun n (_ : Unit) ↦ gradientDescent f η x₀ n) fun n _ ↦ ∇ f (gradientDescent f η x₀ n) :=
    .of_deterministic fun n ↦ by rw [gradientDescent_succ, gradientStep_def]
  have hrate := sgd_nonconvex_rate h hf hm hη hηK
    (by rw [gradientDescent_zero]; exact memLp_const x₀) N
  simp only [integral_const, probReal_univ, one_smul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero] at hrate
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [gradientDescent_zero, one_div, inv_mul_le_iff₀ hN'] at hrate
  calc _ ≤ N * (2 * (f x₀ - m) / (η * N)) := hrate
    _ = 2 * (f x₀ - m) / η := by field_simp

/-! ### Variance zero: strongly convex functions with a constant step -/

/-- With `σ = 0`, the constant-step rate of stochastic gradient descent on a strongly convex smooth
function has no residual term: gradient descent with `0 ≤ η` and `η * K ≤ 1` satisfies
`‖x n - xstar‖ ^ 2 ≤ (1 - η * μ) ^ n * ‖x₀ - xstar‖ ^ 2`. -/
example (hμ : 0 < μ) (hs : StrongConvexOn Set.univ μ f) (hf : LipschitzSmoothWith ℝ K f)
    (hmin : ∀ y, f xstar ≤ f y) (hη : 0 ≤ η) (hηK : η * K ≤ 1) (x₀ : E) (n : ℕ) :
    ‖gradientDescent f η x₀ n - xstar‖ ^ 2 ≤ (1 - η * μ) ^ n * ‖x₀ - xstar‖ ^ 2 := by
  have h : IsSGD (⊥ : Filtration ℕ _) (Measure.dirac ()) f (fun _ ↦ η) 0
      (fun n (_ : Unit) ↦ gradientDescent f η x₀ n) fun n _ ↦ ∇ f (gradientDescent f η x₀ n) :=
    .of_deterministic fun n ↦ by rw [gradientDescent_succ, gradientStep_def]
  simpa using sgd_strongConvex_constant_rate h hμ hs hf hmin hη hηK n

/-- When `0 < η` and `0 < μ < K`, the factor of the direct strongly convex rate of gradient descent
is strictly smaller than the factor `1 - η * μ` of the stochastic rate at `σ = 0`. -/
example (hμ : 0 < μ) (hμK : μ < K) (hη : 0 < η) :
    1 - 2 * η * μ * K / (μ + K) < 1 - η * μ := by
  rw [sub_lt_sub_iff_left, lt_div_iff₀ (by linarith)]
  nlinarith [mul_pos (mul_pos hη hμ) (sub_pos.2 hμK)]

/-- The direct strongly convex rate of gradient descent implies the stochastic rate at `σ = 0`:
on a nontrivial space, where `μ ≤ K`, for `0 ≤ μ`, `0 ≤ η` and `η * K ≤ 1` the factor
`1 - 2 * η * μ * K / (μ + K)` lies in `[0, 1 - η * μ]`, so
`(1 - 2 * η * μ * K / (μ + K)) ^ n * ‖x₀ - xstar‖ ^ 2 ≤ (1 - η * μ) ^ n * ‖x₀ - xstar‖ ^ 2`. -/
example [Nontrivial E] (hμ : 0 ≤ μ) (hs : StrongConvexOn Set.univ μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hmin : ∀ y, f xstar ≤ f y) (hη : 0 ≤ η) (hηK : η * K ≤ 1)
    (x₀ : E) (n : ℕ) :
    ‖gradientDescent f η x₀ n - xstar‖ ^ 2 ≤ (1 - η * μ) ^ n * ‖x₀ - xstar‖ ^ 2 := by
  have hμK : μ ≤ K := hs.le_of_lipschitzSmoothWith hf Set.nontrivial_univ
  have hημ : η * μ ≤ 1 := (mul_le_mul_of_nonneg_left hμK hη).trans hηK
  have hrate := gradientDescent_strongConvex_rate hμ hs hf hmin hη (by linarith) x₀ n
  refine hrate.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ n) (sq_nonneg _))
  all_goals rcases (add_nonneg hμ K.coe_nonneg).eq_or_lt with hμK₀ | hμK₀
  · simp [← hμK₀]
  · rw [sub_nonneg, div_le_one hμK₀]
    nlinarith [mul_le_mul_of_nonneg_left hηK hμ]
  · obtain rfl : μ = 0 := by linarith [K.coe_nonneg]
    simp
  · rw [sub_le_sub_iff_left, le_div_iff₀ hμK₀]
    nlinarith [mul_nonneg (mul_nonneg hη hμ) (sub_nonneg.2 hμK)]

/-! ### Decreasing steps at `n = 0` -/

/-- At `n = 0` the decreasing-step rate of stochastic gradient descent on a strongly convex smooth
function, started at a deterministic point `x₀` with `4 * σ ^ 2 / μ ^ 2 ≤ n₀ * ‖x₀ - xstar‖ ^ 2`
(for instance with `σ = 0`), reads `‖x₀ - xstar‖ ^ 2 ≤ n₀ * ‖x₀ - xstar‖ ^ 2 / n₀`, and its right
side equals `‖x₀ - xstar‖ ^ 2`. -/
example {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m₀} {x g : ℕ → Ω → E} [Nontrivial E] {n₀ : ℕ} {x₀ : E}
    (h : IsSGD ℱ P f (fun n ↦ 2 / (μ * (n + n₀))) σ x g) (hx₀ : x 0 = fun _ ↦ x₀)
    (hμ : 0 < μ) (hs : StrongConvexOn Set.univ μ f) (hf : LipschitzSmoothWith ℝ K f)
    (hmin : ∀ y, f xstar ≤ f y) (hn₀ : 2 * K / μ ≤ n₀)
    (hσ : 4 * σ ^ 2 / μ ^ 2 ≤ n₀ * ‖x₀ - xstar‖ ^ 2) :
    ‖x₀ - xstar‖ ^ 2 ≤ n₀ * ‖x₀ - xstar‖ ^ 2 / n₀ ∧
      n₀ * ‖x₀ - xstar‖ ^ 2 / n₀ = ‖x₀ - xstar‖ ^ 2 := by
  have h2 : (2 : ℝ) ≤ n₀ := by
    refine le_trans ?_ hn₀
    rw [le_div_iff₀ hμ]
    linarith [hs.le_of_lipschitzSmoothWith hf Set.nontrivial_univ]
  have hrate := sgd_strongConvex_rate h hμ hs hf hmin hn₀ 0
  simp only [hx₀, integral_const, probReal_univ, one_smul, CharP.cast_eq_zero, zero_add,
    max_eq_left hσ] at hrate
  exact ⟨hrate, mul_div_cancel_left₀ _ (by positivity)⟩

end TauCeti.Examples.StochasticGradientDescent
