/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.StochasticGradientDescent
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stochastic gradient descent on an isotropic quadratic

Let `f` have gradient `∇ f y = μ • y`, for instance `f y = μ / 2 * ‖y‖ ^ 2`; the moment
computations below use only this hypothesis. Since `∇ f` is `0` wherever `f` is not differentiable,
their optimization interpretation also needs `f` to be differentiable: then
`f y = μ / 2 * ‖y‖ ^ 2 + c` for a constant `c`, so that `0` is a critical point of `f`, and its
minimizer when `0 < μ`. If the oracle of stochastic gradient descent has conditional variance
exactly `σ ^ 2`, the comparison of a stochastic step with the exact gradient step towards `u = 0`
(`TauCeti.IsSGD.condExp_norm_succ_sub_sq_le_gradientStep`) becomes an equality: the
conditional mean square of the next iterate is `(1 - η n * μ) ^ 2 * ‖x n‖ ^ 2 + η n ^ 2 * σ ^ 2`
(`TauCeti.Examples.StochasticGradientDescent.condExp_norm_succ_sq`). With a constant step `η` the
second moments are therefore known exactly
(`TauCeti.Examples.StochasticGradientDescent.integral_norm_sq_eq`), and these computations test the
constants of the general theory.

* **The noise floor is attained.** With `η * μ = 1` one step reaches `0` up to noise,
  and `E[‖x (n + 1)‖ ^ 2] = η ^ 2 * σ ^ 2 = η * σ ^ 2 / μ` for every `n`
  (`TauCeti.Examples.StochasticGradientDescent.integral_norm_succ_sq_of_mul_eq_one`). When
  `f` is differentiable and `0 < μ`, so that `f` is strongly convex with minimizer `0`, this is
  the floor `η * σ ^ 2 / μ` in the rate of stochastic gradient descent with a constant step on a
  strongly convex function.
* **A constant step leaves a positive floor.** For `0 < η * μ < 2` the second moments tend to
  `η * σ ^ 2 / (μ * (2 - η * μ))`
  (`TauCeti.Examples.StochasticGradientDescent.tendsto_integral_norm_sq`), which is positive when
  `σ ≠ 0`. So the iterates do not converge in mean square to `0`, the minimizer of `f` when
  `f` is differentiable and `0 < μ`, which is why convergence needs decreasing steps.
* **Rademacher noise.** On `ℝ`, with `f x = x ^ 2 / 2` and the oracle `x n + ξ n` for noise
  `ξ n` taking the values `±1`, independent of the past and centred, the process is stochastic
  gradient descent with `σ = 1` (`TauCeti.Examples.StochasticGradientDescent.isSGD_rademacher`),
  and `E[x (n + 1) ^ 2 | ℱ n] = (1 - η n) ^ 2 * x n ^ 2 + η n ^ 2`
  (`TauCeti.Examples.StochasticGradientDescent.condExp_sq_succ_rademacher`).

## References

* L. Bottou, F. E. Curtis and J. Nocedal, *Optimization methods for large-scale machine learning*,
  SIAM Rev. 60 (2018), 223–311, Theorem 4.6 (the noise floor of a constant step).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped Gradient

namespace TauCeti.Examples.StochasticGradientDescent

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m₀ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m₀} {f : E → ℝ} {μ σ : ℝ}
  {x g : ℕ → Ω → E}

/-! ### An isotropic quadratic with exact conditional variance -/

/-- **One step on an isotropic quadratic.** Let `∇ f y = μ • y` and let the oracle have
conditional variance exactly `σ ^ 2`. Then one step of stochastic gradient descent started in `L²`
satisfies `E[‖x (n + 1)‖ ^ 2 | ℱ n] = (1 - η n * μ) ^ 2 * ‖x n‖ ^ 2 + η n ^ 2 * σ ^ 2`. -/
theorem condExp_norm_succ_sq [IsFiniteMeasure P] {η : ℕ → ℝ} (h : IsSGD ℱ P f η σ x g)
    (hgrad : ∀ y, ∇ f y = μ • y)
    (hvar : ∀ n, P[fun ω ↦ ‖g n ω - ∇ f (x n ω)‖ ^ 2 | ℱ n] =ᵐ[P] fun _ ↦ σ ^ 2)
    (hx : MemLp (x 0) 2 P) (n : ℕ) :
    P[fun ω ↦ ‖x (n + 1) ω‖ ^ 2 | ℱ n] =ᵐ[P] fun ω ↦
      (1 - η n * μ) ^ 2 * ‖x n ω‖ ^ 2 + η n ^ 2 * σ ^ 2 := by
  have hsplit := h.condExp_norm_sub_smul_oracle_sq n (h.adapted n).aestronglyMeasurable
    (h.memLp_iterate hx n) (η n)
  simp only [← h.step] at hsplit
  filter_upwards [hsplit, hvar n] with ω h₁ h₂
  rw [h₁, h₂, hgrad, smul_smul, show x n ω - (η n * μ) • x n ω = (1 - η n * μ) • x n ω by
    rw [sub_smul, one_smul], norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The expected squared norm of the iterates on an isotropic quadratic obeys the exact recursion
`E[‖x (n + 1)‖ ^ 2] = (1 - η n * μ) ^ 2 * E[‖x n‖ ^ 2] + η n ^ 2 * σ ^ 2`. -/
theorem integral_norm_succ_sq [IsProbabilityMeasure P] {η : ℕ → ℝ} (h : IsSGD ℱ P f η σ x g)
    (hgrad : ∀ y, ∇ f y = μ • y)
    (hvar : ∀ n, P[fun ω ↦ ‖g n ω - ∇ f (x n ω)‖ ^ 2 | ℱ n] =ᵐ[P] fun _ ↦ σ ^ 2)
    (hx : MemLp (x 0) 2 P) (n : ℕ) :
    ∫ ω, ‖x (n + 1) ω‖ ^ 2 ∂P =
      (1 - η n * μ) ^ 2 * (∫ ω, ‖x n ω‖ ^ 2 ∂P) + η n ^ 2 * σ ^ 2 := by
  rw [← integral_condExp (ℱ.le n), integral_congr_ae (condExp_norm_succ_sq h hgrad hvar hx n),
    integral_add ((((h.memLp_iterate hx n).integrable_norm_pow two_ne_zero)).const_mul _)
      (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]

/-- **The exact second moments with a constant step.** On an isotropic quadratic with exact
conditional variance `σ ^ 2`, stochastic gradient descent with constant step `η` started in `L²`
satisfies `E[‖x n‖ ^ 2] = ((1 - η * μ) ^ 2) ^ n * E[‖x 0‖ ^ 2] +
η ^ 2 * σ ^ 2 * ∑_{i < n} ((1 - η * μ) ^ 2) ^ i`. -/
theorem integral_norm_sq_eq [IsProbabilityMeasure P] {η : ℝ}
    (h : IsSGD ℱ P f (fun _ ↦ η) σ x g) (hgrad : ∀ y, ∇ f y = μ • y)
    (hvar : ∀ n, P[fun ω ↦ ‖g n ω - ∇ f (x n ω)‖ ^ 2 | ℱ n] =ᵐ[P] fun _ ↦ σ ^ 2)
    (hx : MemLp (x 0) 2 P) (n : ℕ) :
    ∫ ω, ‖x n ω‖ ^ 2 ∂P = ((1 - η * μ) ^ 2) ^ n * (∫ ω, ‖x 0 ω‖ ^ 2 ∂P) +
      η ^ 2 * σ ^ 2 * ∑ i ∈ range n, ((1 - η * μ) ^ 2) ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [integral_norm_succ_sq h hgrad hvar hx n, ih, sum_range_succ', pow_zero, pow_succ']
    simp only [pow_succ']
    rw [← mul_sum]
    ring

/-- **The noise floor is attained.** On an isotropic quadratic with exact conditional variance
`σ ^ 2`, a step `η n = 1 / μ` lands the next iterate at mean square distance
`E[‖x (n + 1)‖ ^ 2] = η n ^ 2 * σ ^ 2 = η n * σ ^ 2 / μ` from `0`, whatever the distribution of
`x n`. When `f` is moreover differentiable, `0` is its critical point, and its minimizer when
`0 < μ`. -/
theorem integral_norm_succ_sq_of_mul_eq_one [IsProbabilityMeasure P] {η : ℕ → ℝ}
    (h : IsSGD ℱ P f η σ x g) (hgrad : ∀ y, ∇ f y = μ • y)
    (hvar : ∀ n, P[fun ω ↦ ‖g n ω - ∇ f (x n ω)‖ ^ 2 | ℱ n] =ᵐ[P] fun _ ↦ σ ^ 2)
    (hx : MemLp (x 0) 2 P) {n : ℕ} (hημ : η n * μ = 1) :
    ∫ ω, ‖x (n + 1) ω‖ ^ 2 ∂P = η n ^ 2 * σ ^ 2 := by
  rw [integral_norm_succ_sq h hgrad hvar hx n, hημ]
  ring

/-- **A constant step leaves a positive floor.** On an isotropic quadratic with exact conditional
variance `σ ^ 2` and a constant step `η` with `0 < η * μ < 2`, the second moments of stochastic
gradient descent started in `L²` tend to `η * σ ^ 2 / (μ * (2 - η * μ))`, whatever the start. When
`σ ≠ 0` this limit is positive, so the iterates do not converge in mean square to `0`, which is
the minimizer of `f` when `f` is moreover differentiable and `0 < μ`. -/
theorem tendsto_integral_norm_sq [IsProbabilityMeasure P] {η : ℝ}
    (h : IsSGD ℱ P f (fun _ ↦ η) σ x g) (hgrad : ∀ y, ∇ f y = μ • y)
    (hvar : ∀ n, P[fun ω ↦ ‖g n ω - ∇ f (x n ω)‖ ^ 2 | ℱ n] =ᵐ[P] fun _ ↦ σ ^ 2)
    (hx : MemLp (x 0) 2 P) (hημ₀ : 0 < η * μ) (hημ₂ : η * μ < 2) :
    Tendsto (fun n ↦ ∫ ω, ‖x n ω‖ ^ 2 ∂P) atTop (𝓝 (η * σ ^ 2 / (μ * (2 - η * μ)))) := by
  set r := (1 - η * μ) ^ 2 with hr
  have hr₀ : 0 ≤ r := sq_nonneg _
  have hr₁ : r < 1 := by
    rw [hr, sq_lt_one_iff_abs_lt_one, abs_lt]
    constructor <;> linarith
  have hlim : Tendsto (fun n ↦ r ^ n * (∫ ω, ‖x 0 ω‖ ^ 2 ∂P) +
      η ^ 2 * σ ^ 2 * ∑ i ∈ range n, r ^ i) atTop
      (𝓝 (0 * (∫ ω, ‖x 0 ω‖ ^ 2 ∂P) + η ^ 2 * σ ^ 2 * (1 - r)⁻¹)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).mul_const _).add
      (((hasSum_geometric_of_lt_one hr₀ hr₁).tendsto_sum_nat).const_mul _)
  have hval : 0 * (∫ ω, ‖x 0 ω‖ ^ 2 ∂P) + η ^ 2 * σ ^ 2 * (1 - r)⁻¹ =
      η * σ ^ 2 / (μ * (2 - η * μ)) := by
    have hμ : μ ≠ 0 := by rintro rfl; simp at hημ₀
    have h2 : 2 - η * μ ≠ 0 := by linarith
    rw [hr, show 1 - (1 - η * μ) ^ 2 = η * μ * (2 - η * μ) by ring]
    field_simp
    ring
  rw [hval] at hlim
  exact hlim.congr fun n ↦ (integral_norm_sq_eq h hgrad hvar hx n).symm

/-! ### Rademacher noise on the real line -/

/-- The gradient of the half square `x ↦ x ^ 2 / 2` on `ℝ` is the identity. -/
theorem gradient_sq_div_two : ∇ (fun x : ℝ ↦ x ^ 2 / 2) = id := by
  funext y
  have hf : (fun x : ℝ ↦ x ^ 2 / 2) = fun x : ℝ ↦ 1 / 2 * ‖x‖ ^ 2 + 0 := by
    funext x
    rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [hf, gradient_mul_norm_sq_add, one_smul, id]

variable {x ξ : ℕ → Ω → ℝ} {η : ℕ → ℝ}

/-- **Rademacher noise gives stochastic gradient descent.** On `ℝ`, let `ξ n` take the values
`±1`, be revealed at time `n + 1`, independent of the past `ℱ n` and centred. Then the recursion
`x (n + 1) = x n - η n * (x n + ξ n)`, started at a square integrable point known at time `0`, is
stochastic gradient descent on `x ↦ x ^ 2 / 2` with the oracle `x n + ξ n` and `σ = 1`. -/
theorem isSGD_rademacher [IsProbabilityMeasure P] (hx₀ : StronglyMeasurable[ℱ 0] (x 0))
    (hx : MemLp (x 0) 2 P) (hstep : ∀ n ω, x (n + 1) ω = x n ω - η n * (x n ω + ξ n ω))
    (hξ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ₁ : ∀ n ω, |ξ n ω| = 1)
    (hind : ∀ n, Indep ((borel ℝ).comap (ξ n)) (ℱ n) P) (hmean : ∀ n, ∫ ω, ξ n ω ∂P = 0) :
    IsSGD ℱ P (fun x : ℝ ↦ x ^ 2 / 2) η 1 x (fun n ω ↦ x n ω + ξ n ω) := by
  have hL : LipschitzWith 1 (∇ fun x : ℝ ↦ x ^ 2 / 2) := by
    rw [gradient_sq_div_two]
    exact LipschitzWith.id
  have hξ₂ (n : ℕ) : MemLp (ξ n) 2 P :=
    .of_bound ((hξ n).mono (ℱ.le _)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hξ₁ n ω).le)
  have h := IsSGD.of_indep_noise (σ := 1) hL hx₀ hx (by simpa [gradient_sq_div_two] using hstep)
    hξ hξ₂ hind hmean fun n ↦ by simp [Real.norm_eq_abs, hξ₁]
  simpa only [gradient_sq_div_two, id] using h

/-- Under Rademacher noise the conditional variance of the oracle is exactly `1`. -/
theorem condExp_noise_sq_rademacher [IsFiniteMeasure P] (hξ₁ : ∀ n ω, |ξ n ω| = 1) (n : ℕ) :
    P[fun ω ↦ ‖(x n ω + ξ n ω) - ∇ (fun x : ℝ ↦ x ^ 2 / 2) (x n ω)‖ ^ 2 | ℱ n] =ᵐ[P]
      fun _ ↦ (1 : ℝ) ^ 2 := by
  have hc : (fun ω ↦ ‖(x n ω + ξ n ω) - ∇ (fun x : ℝ ↦ x ^ 2 / 2) (x n ω)‖ ^ 2) =
      fun _ ↦ (1 : ℝ) ^ 2 := by
    funext ω
    rw [gradient_sq_div_two, id, add_sub_cancel_left, Real.norm_eq_abs, hξ₁]
  rw [hc, condExp_const (ℱ.le n)]

/-- **One step under Rademacher noise.** For stochastic gradient descent on `x ↦ x ^ 2 / 2` with
Rademacher noise, `E[x (n + 1) ^ 2 | ℱ n] = (1 - η n) ^ 2 * x n ^ 2 + η n ^ 2`. -/
theorem condExp_sq_succ_rademacher [IsProbabilityMeasure P] (hx₀ : StronglyMeasurable[ℱ 0] (x 0))
    (hx : MemLp (x 0) 2 P) (hstep : ∀ n ω, x (n + 1) ω = x n ω - η n * (x n ω + ξ n ω))
    (hξ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ₁ : ∀ n ω, |ξ n ω| = 1)
    (hind : ∀ n, Indep ((borel ℝ).comap (ξ n)) (ℱ n) P) (hmean : ∀ n, ∫ ω, ξ n ω ∂P = 0)
    (n : ℕ) :
    P[fun ω ↦ x (n + 1) ω ^ 2 | ℱ n] =ᵐ[P] fun ω ↦ (1 - η n) ^ 2 * x n ω ^ 2 + η n ^ 2 := by
  have h := condExp_norm_succ_sq (μ := 1)
    (isSGD_rademacher hx₀ hx hstep hξ hξ₁ hind hmean) (by simp [gradient_sq_div_two])
    (fun n ↦ condExp_noise_sq_rademacher hξ₁ n) hx n
  simpa only [Real.norm_eq_abs, sq_abs, mul_one, one_pow] using h

end TauCeti.Examples.StochasticGradientDescent
