/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.StochasticGradientDescent
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Calculus.Gradient

/-!
# Examples of stochastic gradient descent

With variance bound `σ = 0` stochastic gradient descent is gradient descent: the oracle is almost
surely the gradient, every step is almost surely a gradient step, and conversely gradient descent
is stochastic gradient descent with `σ = 0`. On it the one-step bound for smooth functions is the
sufficient decrease of a gradient step.

Let `f` have gradient `∇ f y = μ • (y - c)`, for instance `f y = μ / 2 * ‖y - c‖ ^ 2`; the moment
computations below use only this hypothesis. Since `∇ f` is `0` wherever `f` is not differentiable,
their optimization interpretation also needs `f` to be differentiable: then
`f y = μ / 2 * ‖y - c‖ ^ 2 + f c`, so that the centre `c` is a critical point of `f`, and its
minimizer when `0 < μ`. If the oracle of stochastic gradient descent has conditional variance
exactly `σ ^ 2`, the comparison of a stochastic step with the exact gradient step towards `u = c`
(`TauCeti.IsSGD.condExp_norm_succ_sub_sq_le_gradientStep`) becomes an equality: the
conditional mean square distance of the next iterate to `c` is
`(1 - η n * μ) ^ 2 * ‖x n - c‖ ^ 2 + η n ^ 2 * σ ^ 2`
(`TauCeti.Examples.StochasticGradientDescent.condExp_norm_succ_sub_sq`). With a constant step `η`
the mean square distances to `c` are therefore known exactly
(`TauCeti.Examples.StochasticGradientDescent.integral_norm_sub_sq_eq`), and these computations test
the constants of the general theory.

* **The noise floor is attained.** With `η * μ = 1` one step reaches `c` up to noise,
  and `E[‖x (n + 1) - c‖ ^ 2] = η ^ 2 * σ ^ 2 = η * σ ^ 2 / μ` for every `n`
  (`TauCeti.Examples.StochasticGradientDescent.integral_norm_succ_sub_sq_of_mul_eq_one`). When
  `f` is differentiable and `0 < μ`, so that `f` is strongly convex with minimizer `c`, this is
  the floor `η * σ ^ 2 / μ` in the rate of stochastic gradient descent with a constant step on a
  strongly convex function.
* **A constant step leaves a positive floor.** For `0 < η * μ < 2` the mean square distances to `c`
  tend to `η * σ ^ 2 / (μ * (2 - η * μ))`
  (`TauCeti.Examples.StochasticGradientDescent.tendsto_integral_norm_sub_sq`), which is positive
  when `σ ≠ 0`. So the iterates do not converge in mean square to `c`, the minimizer of `f` when
  `f` is differentiable and `0 < μ`, which is why convergence needs decreasing steps.
* **Rademacher noise.** On `ℝ`, with `f x = x ^ 2 / 2` and the oracle `x n + ξ n` for noise
  `ξ n` almost surely taking the values `±M`, independent of the past and centred, the process is
  stochastic gradient descent with `σ = M`
  (`TauCeti.Examples.StochasticGradientDescent.isSGD_rademacher`),
  the conditional variance of the oracle is exactly `M ^ 2`, and
  `E[x (n + 1) ^ 2 | ℱ n] = (1 - η n) ^ 2 * x n ^ 2 + η n ^ 2 * M ^ 2`
  (`TauCeti.Examples.StochasticGradientDescent.condExp_succ_sq_rademacher`); for `M = 1` this is
  `(1 - η n) ^ 2 * x n ^ 2 + η n ^ 2`. The one-step bound for smooth functions is an equality
  here, while the one for convex functions at the minimizer `0` is the exact value plus
  `η n * x n ^ 2`, an overestimate when `0 ≤ η n`.
* **Unbiasedness alone is not enough.** After a step of size `η n ≠ 0` under Rademacher noise of
  amplitude `M`, the second moment of the iterate is at least `η n ^ 2 * M ^ 2`, however small
  `x n` is: for a fixed nonzero step, unbiasedness alone gives no upper bound on the next second
  moment that is independent of the noise amplitude `M`.

## References

* L. Bottou, F. E. Curtis and J. Nocedal, *Optimization methods for large-scale machine learning*,
  SIAM Rev. 60 (2018), 223–311, Lemmas 4.2 and 4.4 (the one-step bounds) and Theorem 4.6 (the
  noise floor of a constant step).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped Gradient NNReal

namespace TauCeti.Examples.StochasticGradientDescent

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m₀ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m₀} {f : E → ℝ} {μ σ : ℝ}
  {x g : ℕ → Ω → E}

/-! ### Variance zero -/

section VarianceZero

variable {K : ℝ≥0} {η : ℕ → ℝ}

/-- With `σ = 0`, every step of stochastic gradient descent is almost surely a gradient step. -/
example [SigmaFiniteFiltration P ℱ] (h : IsSGD ℱ P f η 0 x g) (n : ℕ) :
    x (n + 1) =ᵐ[P] fun ω ↦ gradientStep f (η n) (x n ω) := by
  filter_upwards [h.oracle_ae_eq_gradient n] with ω hω
  rw [h.step, hω, gradientStep_def]

/-- Gradient descent with a constant step size is stochastic gradient descent with `σ = 0`. -/
example [IsFiniteMeasure P] (η : ℝ) (x₀ : E) :
    IsSGD ℱ P f (fun _ ↦ η) 0 (fun n _ ↦ gradientDescent f η x₀ n)
      fun n _ ↦ ∇ f (gradientDescent f η x₀ n) :=
  .of_deterministic fun n ↦ by rw [gradientDescent_succ, gradientStep_def]

/-- With `σ = 0`, the one-step bound for smooth functions is the sufficient decrease of a gradient
step: applied to the deterministic iteration started at `y` on a probability space, it gives
`f (y - η • ∇ f y) ≤ f y - η * (1 - K * η / 2) * ‖∇ f y‖ ^ 2`. -/
example [IsProbabilityMeasure P] (hf : LipschitzSmoothWith ℝ K f) (η : ℝ) (y : E) :
    f (y - η • ∇ f y) ≤ f y - η * (1 - K * η / 2) * ‖∇ f y‖ ^ 2 := by
  have h : IsSGD ℱ P f (fun _ ↦ η) 0 (fun n _ ↦ gradientDescent f η y n)
      fun n _ ↦ ∇ f (gradientDescent f η y n) :=
    .of_deterministic fun n ↦ by rw [gradientDescent_succ, gradientStep_def]
  have hb := h.condExp_apply_succ_le hf (by rw [gradientDescent_zero]; exact memLp_const y) 0
  rw [condExp_const (ℱ.le 0)] at hb
  obtain ⟨_, hω⟩ := hb.exists
  simpa [gradientDescent_succ, gradientStep_def] using hω

end VarianceZero

/-! ### An isotropic quadratic with exact conditional variance -/

/-- **One step on an isotropic quadratic.** Let `∇ f y = μ • (y - c)` and let the oracle have
conditional variance exactly `σ ^ 2`. Then one step of stochastic gradient descent started in `L²`
satisfies
`E[‖x (n + 1) - c‖ ^ 2 | ℱ n] = (1 - η n * μ) ^ 2 * ‖x n - c‖ ^ 2 + η n ^ 2 * σ ^ 2`. -/
theorem condExp_norm_succ_sub_sq [IsFiniteMeasure P] {η : ℕ → ℝ} {c : E}
    (h : IsSGD ℱ P f η σ x g) (hgrad : ∀ y, ∇ f y = μ • (y - c))
    {n : ℕ} (hvar : P[fun ω ↦ ‖g n ω - ∇ f (x n ω)‖ ^ 2 | ℱ n] =ᵐ[P] fun _ ↦ σ ^ 2)
    (hx : MemLp (x 0) 2 P) :
    P[fun ω ↦ ‖x (n + 1) ω - c‖ ^ 2 | ℱ n] =ᵐ[P] fun ω ↦
      (1 - η n * μ) ^ 2 * ‖x n ω - c‖ ^ 2 + η n ^ 2 * σ ^ 2 := by
  have hsplit := h.condExp_norm_sub_smul_oracle_sq n (y := fun ω ↦ x n ω - c)
    ((h.adapted n).sub stronglyMeasurable_const).aestronglyMeasurable
    ((h.memLp_iterate hx n).sub (memLp_const c)) (η n)
  simp only [sub_right_comm _ c, ← h.step] at hsplit
  filter_upwards [hsplit, hvar] with ω h₁ h₂
  rw [h₁, h₂, hgrad, smul_smul, sub_right_comm,
    show x n ω - c - (η n * μ) • (x n ω - c) = (1 - η n * μ) • (x n ω - c) by
      rw [sub_smul, one_smul], norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The expected squared distance of the iterates to the centre `c` of an isotropic quadratic obeys
the exact recursion
`E[‖x (n + 1) - c‖ ^ 2] = (1 - η n * μ) ^ 2 * E[‖x n - c‖ ^ 2] + η n ^ 2 * σ ^ 2`. -/
theorem integral_norm_succ_sub_sq [IsProbabilityMeasure P] {η : ℕ → ℝ} {c : E}
    (h : IsSGD ℱ P f η σ x g) (hgrad : ∀ y, ∇ f y = μ • (y - c))
    {n : ℕ} (hvar : P[fun ω ↦ ‖g n ω - ∇ f (x n ω)‖ ^ 2 | ℱ n] =ᵐ[P] fun _ ↦ σ ^ 2)
    (hx : MemLp (x 0) 2 P) :
    ∫ ω, ‖x (n + 1) ω - c‖ ^ 2 ∂P =
      (1 - η n * μ) ^ 2 * (∫ ω, ‖x n ω - c‖ ^ 2 ∂P) + η n ^ 2 * σ ^ 2 := by
  rw [← integral_condExp (ℱ.le n), integral_congr_ae (condExp_norm_succ_sub_sq h hgrad hvar hx),
    integral_add ((h.integrable_norm_iterate_sub_sq hx c n).const_mul _)
      (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]

/-- **The exact mean square distances with a constant step.** On an isotropic quadratic of centre
`c` with exact conditional variance `σ ^ 2`, stochastic gradient descent with constant step `η`
started in `L²` satisfies `E[‖x n - c‖ ^ 2] = ((1 - η * μ) ^ 2) ^ n * E[‖x 0 - c‖ ^ 2] +
η ^ 2 * σ ^ 2 * ∑_{i < n} ((1 - η * μ) ^ 2) ^ i`. -/
theorem integral_norm_sub_sq_eq [IsProbabilityMeasure P] {η : ℝ} {c : E}
    (h : IsSGD ℱ P f (fun _ ↦ η) σ x g) (hgrad : ∀ y, ∇ f y = μ • (y - c))
    (hvar : ∀ n, P[fun ω ↦ ‖g n ω - ∇ f (x n ω)‖ ^ 2 | ℱ n] =ᵐ[P] fun _ ↦ σ ^ 2)
    (hx : MemLp (x 0) 2 P) (n : ℕ) :
    ∫ ω, ‖x n ω - c‖ ^ 2 ∂P = ((1 - η * μ) ^ 2) ^ n * (∫ ω, ‖x 0 ω - c‖ ^ 2 ∂P) +
      η ^ 2 * σ ^ 2 * ∑ i ∈ range n, ((1 - η * μ) ^ 2) ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [integral_norm_succ_sub_sq h hgrad (hvar n) hx, ih, sum_range_succ', pow_zero, pow_succ']
    simp only [pow_succ']
    rw [← mul_sum]
    ring

/-- On an isotropic quadratic with `μ ≠ 0` every iterate is in `L²`, whatever the start: it is
recovered from the gradient there, `x n = μ⁻¹ • ∇ f (x n) + c`, and the gradients are in `L²`. -/
private theorem memLp_iterate_of_gradient_eq [IsFiniteMeasure P] {η : ℕ → ℝ} {c : E}
    (h : IsSGD ℱ P f η σ x g) (hgrad : ∀ y, ∇ f y = μ • (y - c)) (hμ : μ ≠ 0) (n : ℕ) :
    MemLp (x n) 2 P :=
  (((h.memLp_gradient n).const_smul μ⁻¹).add (memLp_const c)).ae_eq <| .of_forall fun ω ↦ by
    simp [hgrad, smul_smul, inv_mul_cancel₀ hμ]

/-- **The noise floor is attained.** On an isotropic quadratic of centre `c` with exact conditional
variance `σ ^ 2`, a step `η n = 1 / μ` lands the next iterate at mean square distance
`E[‖x (n + 1) - c‖ ^ 2] = η n ^ 2 * σ ^ 2 = η n * σ ^ 2 / μ` from `c`, whatever the distribution of
`x n`. When `f` is moreover differentiable, `c` is its critical point, and its minimizer when
`0 < μ`. -/
theorem integral_norm_succ_sub_sq_of_mul_eq_one [IsProbabilityMeasure P] {η : ℕ → ℝ} {c : E}
    (h : IsSGD ℱ P f η σ x g) (hgrad : ∀ y, ∇ f y = μ • (y - c))
    {n : ℕ} (hvar : P[fun ω ↦ ‖g n ω - ∇ f (x n ω)‖ ^ 2 | ℱ n] =ᵐ[P] fun _ ↦ σ ^ 2)
    (hημ : η n * μ = 1) :
    ∫ ω, ‖x (n + 1) ω - c‖ ^ 2 ∂P = η n ^ 2 * σ ^ 2 := by
  have hμ : μ ≠ 0 := right_ne_zero_of_mul (hημ.symm ▸ one_ne_zero)
  rw [integral_norm_succ_sub_sq h hgrad hvar (memLp_iterate_of_gradient_eq h hgrad hμ 0), hημ]
  ring

/-- **A constant step leaves a positive floor.** On an isotropic quadratic of centre `c` with exact
conditional variance `σ ^ 2` and a constant step `η` with `0 < η * μ < 2`, the mean square distances
to `c` of stochastic gradient descent tend to `η * σ ^ 2 / (μ * (2 - η * μ))`, whatever the
start. When `σ ≠ 0` this limit is positive, so the iterates do not converge in mean
square to `c`, which is the minimizer of `f` when `f` is moreover differentiable and `0 < μ`. -/
theorem tendsto_integral_norm_sub_sq [IsProbabilityMeasure P] {η : ℝ} {c : E}
    (h : IsSGD ℱ P f (fun _ ↦ η) σ x g) (hgrad : ∀ y, ∇ f y = μ • (y - c))
    (hvar : ∀ n, P[fun ω ↦ ‖g n ω - ∇ f (x n ω)‖ ^ 2 | ℱ n] =ᵐ[P] fun _ ↦ σ ^ 2)
    (hημ₀ : 0 < η * μ) (hημ₂ : η * μ < 2) :
    Tendsto (fun n ↦ ∫ ω, ‖x n ω - c‖ ^ 2 ∂P) atTop (𝓝 (η * σ ^ 2 / (μ * (2 - η * μ)))) := by
  set r := (1 - η * μ) ^ 2 with hr
  have hr₀ : 0 ≤ r := sq_nonneg _
  have hr₁ : r < 1 := by
    rw [hr, sq_lt_one_iff_abs_lt_one, abs_lt]
    constructor <;> linarith
  have hlim : Tendsto (fun n ↦ r ^ n * (∫ ω, ‖x 0 ω - c‖ ^ 2 ∂P) +
      η ^ 2 * σ ^ 2 * ∑ i ∈ range n, r ^ i) atTop
      (𝓝 (0 * (∫ ω, ‖x 0 ω - c‖ ^ 2 ∂P) + η ^ 2 * σ ^ 2 * (1 - r)⁻¹)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).mul_const _).add
      (((hasSum_geometric_of_lt_one hr₀ hr₁).tendsto_sum_nat).const_mul _)
  have hμ : μ ≠ 0 := by rintro rfl; simp at hημ₀
  have hval : 0 * (∫ ω, ‖x 0 ω - c‖ ^ 2 ∂P) + η ^ 2 * σ ^ 2 * (1 - r)⁻¹ =
      η * σ ^ 2 / (μ * (2 - η * μ)) := by
    have h2 : 2 - η * μ ≠ 0 := by linarith
    rw [hr, show 1 - (1 - η * μ) ^ 2 = η * μ * (2 - η * μ) by ring]
    field_simp
    ring
  rw [hval] at hlim
  exact hlim.congr fun n ↦
    (integral_norm_sub_sq_eq h hgrad hvar (memLp_iterate_of_gradient_eq h hgrad hμ 0) n).symm


/-! ### Rademacher noise on the real line -/

section Rademacher

variable {x ξ : ℕ → Ω → ℝ} {η : ℕ → ℝ} {M : ℝ}

/-- The half square on `ℝ` is `1`-smooth, the constant `K = 1` of the one-step bound below; its
gradient is the identity by `TauCeti.gradient_sq_div_two`. -/
example : LipschitzSmoothWith ℝ 1 fun x : ℝ ↦ x ^ 2 / 2 :=
  .of_lipschitzWith_gradient (by fun_prop) <| by
    rw [gradient_sq_div_two]
    exact LipschitzWith.id

/-- **Rademacher noise gives stochastic gradient descent.** On `ℝ`, let `ξ n` almost surely take
the values `±M`, be revealed at time `n + 1`, independent of the past `ℱ n` and centred. Then the
recursion `x (n + 1) = x n - η n * (x n + ξ n)`, started at a square integrable point known at
time `0`, is stochastic gradient descent on `x ↦ x ^ 2 / 2` with the oracle `x n + ξ n` and
`σ = M`. -/
theorem isSGD_rademacher [IsProbabilityMeasure P] (hx₀ : StronglyMeasurable[ℱ 0] (x 0))
    (hx : MemLp (x 0) 2 P) (hstep : ∀ n ω, x (n + 1) ω = x n ω - η n * (x n ω + ξ n ω))
    (hξ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ₁ : ∀ n, ∀ᵐ ω ∂P, |ξ n ω| = M)
    (hind : ∀ n, Indep ((borel ℝ).comap (ξ n)) (ℱ n) P) (hmean : ∀ n, ∫ ω, ξ n ω ∂P = 0) :
    IsSGD ℱ P (fun x : ℝ ↦ x ^ 2 / 2) η M x (fun n ω ↦ x n ω + ξ n ω) := by
  have hL : LipschitzWith 1 (∇ fun x : ℝ ↦ x ^ 2 / 2) := by
    rw [gradient_sq_div_two]
    exact LipschitzWith.id
  have hξ₂ (n : ℕ) : MemLp (ξ n) 2 P :=
    .of_bound ((hξ n).mono (ℱ.le _)).aestronglyMeasurable M
      ((hξ₁ n).mono fun ω hω ↦ ((Real.norm_eq_abs _).trans hω).le)
  have hvar (n : ℕ) : ∫ ω, ‖ξ n ω‖ ^ 2 ∂P ≤ M ^ 2 := by
    rw [integral_congr_ae ((hξ₁ n).mono fun ω hω ↦ by rw [Real.norm_eq_abs, hω])]
    simp
  have h := IsSGD.of_indep_noise (σ := M) hL hx₀ hx (by simpa using hstep)
    hξ hξ₂ hind hmean hvar
  simpa only [gradient_sq_div_two, id] using h

/-- Under noise of amplitude `M` the conditional mean squared error of the oracle `x n + ξ n`
about the gradient `x n` is exactly `M ^ 2`. When the oracle is conditionally unbiased, as under
the hypotheses of `TauCeti.Examples.StochasticGradientDescent.isSGD_rademacher`, this is its
conditional variance. -/
theorem condExp_noise_sq_rademacher [IsFiniteMeasure P] (hξ₁ : ∀ n, ∀ᵐ ω ∂P, |ξ n ω| = M)
    (n : ℕ) :
    P[fun ω ↦ ‖(x n ω + ξ n ω) - ∇ (fun x : ℝ ↦ x ^ 2 / 2) (x n ω)‖ ^ 2 | ℱ n] =ᵐ[P]
      fun _ ↦ M ^ 2 := by
  have hc : (fun ω ↦ ‖(x n ω + ξ n ω) - ∇ (fun x : ℝ ↦ x ^ 2 / 2) (x n ω)‖ ^ 2) =ᵐ[P]
      fun _ ↦ M ^ 2 := (hξ₁ n).mono fun ω hω ↦ by
    simp only [gradient_sq_div_two, id, add_sub_cancel_left, Real.norm_eq_abs, hω]
  exact (condExp_congr_ae hc).trans (.of_eq (condExp_const (ℱ.le n) _))

/-- **One step under Rademacher noise.** For stochastic gradient descent on `x ↦ x ^ 2 / 2` with
Rademacher noise of amplitude `M`,
`E[x (n + 1) ^ 2 | ℱ n] = (1 - η n) ^ 2 * x n ^ 2 + η n ^ 2 * M ^ 2`. -/
theorem condExp_succ_sq_rademacher [IsProbabilityMeasure P] (hx₀ : StronglyMeasurable[ℱ 0] (x 0))
    (hx : MemLp (x 0) 2 P) (hstep : ∀ n ω, x (n + 1) ω = x n ω - η n * (x n ω + ξ n ω))
    (hξ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ₁ : ∀ n, ∀ᵐ ω ∂P, |ξ n ω| = M)
    (hind : ∀ n, Indep ((borel ℝ).comap (ξ n)) (ℱ n) P) (hmean : ∀ n, ∫ ω, ξ n ω ∂P = 0)
    (n : ℕ) :
    P[fun ω ↦ x (n + 1) ω ^ 2 | ℱ n] =ᵐ[P] fun ω ↦
      (1 - η n) ^ 2 * x n ω ^ 2 + η n ^ 2 * M ^ 2 := by
  have h := condExp_norm_succ_sub_sq (μ := 1) (c := 0)
    (isSGD_rademacher hx₀ hx hstep hξ hξ₁ hind hmean) (by simp)
    (condExp_noise_sq_rademacher hξ₁ n) hx
  simpa only [sub_zero, Real.norm_eq_abs, sq_abs, mul_one] using h

/-- Since the conditional variance of the Rademacher oracle is exactly `M ^ 2`, `M ^ 2` is the
smallest admissible value of `σ ^ 2`: if the process is stochastic gradient descent with variance
bound `σ`, then `M ^ 2 ≤ σ ^ 2`. -/
example [IsProbabilityMeasure P] (hξ₁ : ∀ n, ∀ᵐ ω ∂P, |ξ n ω| = M)
    (h : IsSGD ℱ P (fun x ↦ x ^ 2 / 2) η σ x fun n ω ↦ x n ω + ξ n ω) (n : ℕ) :
    M ^ 2 ≤ σ ^ 2 :=
  ((condExp_noise_sq_rademacher hξ₁ n).symm.trans_le (h.variance n)).exists.choose_spec

variable [IsProbabilityMeasure P] (hx₀ : StronglyMeasurable[ℱ 0] (x 0)) (hx : MemLp (x 0) 2 P)
  (hstep : ∀ n ω, x (n + 1) ω = x n ω - η n * (x n ω + ξ n ω))
  (hξ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n))
  (hind : ∀ n, Indep ((borel ℝ).comap (ξ n)) (ℱ n) P) (hmean : ∀ n, ∫ ω, ξ n ω ∂P = 0)
include hx₀ hx hstep hξ hind hmean

/-- For noise uniform on `{-1, 1}` the process is stochastic gradient descent with `σ = 1`, and
`E[x (n + 1) ^ 2 | ℱ n] = (1 - η n) ^ 2 * x n ^ 2 + η n ^ 2`. -/
example (hξ₁ : ∀ n, ∀ᵐ ω ∂P, |ξ n ω| = 1) (n : ℕ) :
    IsSGD ℱ P (fun x : ℝ ↦ x ^ 2 / 2) η 1 x (fun n ω ↦ x n ω + ξ n ω) ∧
      P[fun ω ↦ x (n + 1) ω ^ 2 | ℱ n] =ᵐ[P] fun ω ↦ (1 - η n) ^ 2 * x n ω ^ 2 + η n ^ 2 :=
  ⟨isSGD_rademacher hx₀ hx hstep hξ hξ₁ hind hmean, by
    simpa using condExp_succ_sq_rademacher hx₀ hx hstep hξ hξ₁ hind hmean n⟩

variable (hξ₁ : ∀ n, ∀ᵐ ω ∂P, |ξ n ω| = M)
include hξ₁

/-- The one-step bound for smooth functions, `TauCeti.IsSGD.condExp_apply_succ_le` with `K = 1`
and `σ = M`, is an equality on the half square with Rademacher noise. -/
example (n : ℕ) :
    P[fun ω ↦ x (n + 1) ω ^ 2 / 2 | ℱ n] =ᵐ[P] fun ω ↦
      x n ω ^ 2 / 2 - η n * (1 - 1 * η n / 2) *
        ‖∇ (fun x : ℝ ↦ x ^ 2 / 2) (x n ω)‖ ^ 2 + 1 * η n ^ 2 * M ^ 2 / 2 := by
  have hhalf : (fun ω ↦ x (n + 1) ω ^ 2 / 2) = (2⁻¹ : ℝ) • fun ω ↦ x (n + 1) ω ^ 2 :=
    funext fun ω ↦ by simp [div_eq_inv_mul]
  rw [hhalf]
  filter_upwards [condExp_smul (μ := P) (2⁻¹ : ℝ) (fun ω ↦ x (n + 1) ω ^ 2) (ℱ n),
    condExp_succ_sq_rademacher hx₀ hx hstep hξ hξ₁ hind hmean n] with ω h₁ h₂
  simp only [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul] at h₁
  rw [h₁, h₂, gradient_sq_div_two, id, Real.norm_eq_abs, sq_abs]
  ring

/-- The one-step bound for convex functions, `TauCeti.IsSGD.condExp_norm_succ_sub_sq_le` at the
minimizer `u = 0` with `σ = M`, is the exact conditional second moment on the half square with
Rademacher noise plus `η n * x n ^ 2`, an overestimate when `0 ≤ η n`. The bound uses only the
tangent inequality `f u ≥ f (x n) + ⟪∇ f (x n), u - x n⟫`, which here is strict by `x n ^ 2 / 2`
when `x n ≠ 0`. -/
example (n : ℕ) :
    P[fun ω ↦ ‖x (n + 1) ω - 0‖ ^ 2 | ℱ n] =ᵐ[P] fun ω ↦
      ‖x n ω - 0‖ ^ 2 - 2 * η n * (x n ω ^ 2 / 2 - 0 ^ 2 / 2) +
        η n ^ 2 * (‖∇ (fun x : ℝ ↦ x ^ 2 / 2) (x n ω)‖ ^ 2 + M ^ 2) - η n * x n ω ^ 2 := by
  simp only [sub_zero, Real.norm_eq_abs, sq_abs]
  filter_upwards [condExp_succ_sq_rademacher hx₀ hx hstep hξ hξ₁ hind hmean n] with ω hω
  rw [hω, gradient_sq_div_two, id]
  ring

/-- **Unbiasedness alone is not enough.** After a step of size `η n`, the second moment of the
iterate is `(1 - η n) ^ 2 * E[x n ^ 2] + η n ^ 2 * M ^ 2`, so it is at least `η n ^ 2 * M ^ 2`:
for a fixed nonzero step, unbiasedness alone gives no upper bound on the next second moment that
is independent of the noise amplitude `M`, although every oracle is unbiased. -/
example (n : ℕ) :
    ∫ ω, x (n + 1) ω ^ 2 ∂P = (1 - η n) ^ 2 * ∫ ω, x n ω ^ 2 ∂P + η n ^ 2 * M ^ 2 ∧
      η n ^ 2 * M ^ 2 ≤ ∫ ω, x (n + 1) ω ^ 2 ∂P := by
  have he : ∫ ω, x (n + 1) ω ^ 2 ∂P = (1 - η n) ^ 2 * ∫ ω, x n ω ^ 2 ∂P + η n ^ 2 * M ^ 2 := by
    simpa only [sub_zero, Real.norm_eq_abs, sq_abs, mul_one] using
      integral_norm_succ_sub_sq (μ := 1) (c := 0)
        (isSGD_rademacher hx₀ hx hstep hξ hξ₁ hind hmean) (by simp)
        (condExp_noise_sq_rademacher hξ₁ n) hx
  refine ⟨he, he ▸ le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) ?_)⟩
  exact integral_nonneg fun _ ↦ sq_nonneg _

end Rademacher

end TauCeti.Examples.StochasticGradientDescent
