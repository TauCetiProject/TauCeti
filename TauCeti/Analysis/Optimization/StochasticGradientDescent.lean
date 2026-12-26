/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted
public import TauCeti.Analysis.Optimization.GradientDescent.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Optimization.ConvexSmooth
import TauCeti.Analysis.Optimization.GradientDescent.StrongConvex
import TauCeti.Analysis.Optimization.LipschitzSmooth.Integrability
import TauCeti.Analysis.Optimization.SubgradientMethod
import TauCeti.MeasureTheory.Function.ConditionalExpectation.L2
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.Probability.Independence.CondExp

/-!
# Stochastic gradient descent

Let `f` be a real function on a real Hilbert space and `ℱ` a filtration on a probability space.
Stochastic gradient descent with step sizes `η n` moves from the random point `x n` to
`x (n + 1) = x n - η n • g n`, where the oracle `g n` is an unbiased estimate of the gradient
`∇ f (x n)`, given the past `ℱ n`, with conditional variance at most `σ ^ 2`
(`TauCeti.IsSGD`).

For square integrable `x 0`, all iterates, oracles and gradients are square integrable, and one
step obeys two conditional bounds. For `K`-smooth `f`,

`E[f (x (n + 1)) | ℱ n] ≤ f (x n) - η n * (1 - K * η n / 2) * ‖∇ f (x n)‖ ^ 2 +
  K * η n ^ 2 * σ ^ 2 / 2`,

which is the sufficient decrease of a gradient step up to a variance term, and for convex
differentiable `f`, `0 ≤ η n` and every point `u`,

`E[‖x (n + 1) - u‖ ^ 2 | ℱ n] ≤ ‖x n - u‖ ^ 2 - 2 * η n * (f (x n) - f u) +
  η n ^ 2 * (‖∇ f (x n)‖ ^ 2 + σ ^ 2)`.

They are the almost supermartingale inequalities from which rates in expectation and almost sure
convergence are derived. Here the first one gives the rate for a nonconvex smooth function bounded
below by `m`: with a constant step `0 < η`, `η * K ≤ 1`, the average of
`E[‖∇ f (x n)‖ ^ 2]` over the first `N ≥ 1` iterates is at most
`2 * (E[f (x 0)] - m) / (η * N) + K * η * σ ^ 2`.

For a `μ`-strongly convex `K`-smooth `f` with `0 < μ` and minimizer `x⋆`, a gradient step with
`0 ≤ η` and `η * K ≤ 1` contracts the squared distance to `x⋆` by the factor `1 - η * μ`, so

`E[‖x (n + 1) - x⋆‖ ^ 2] ≤ (1 - η n * μ) * E[‖x n - x⋆‖ ^ 2] + η n ^ 2 * σ ^ 2`.

With a constant step `η` this bounds `E[‖x n - x⋆‖ ^ 2]` by a geometrically decaying term
`(1 - η * μ) ^ n * E[‖x 0 - x⋆‖ ^ 2]` plus the residual `η * σ ^ 2 / μ`; the first term decays only
for `0 < η`, and `η = 0` gives no decay. With the steps `2 / (μ * (n + n₀))`, `2 * K / μ ≤ n₀`,
it gives the rate `O(1 / n)`. For `0 < μ` the iterates are automatically square integrable,
because the oracles are (`TauCeti.IsSGD.memLp_iterate_of_strongConvexOn`).

## Main definitions

* `TauCeti.IsSGD`: `x` are the iterates of stochastic gradient descent on `f` driven by the
  unbiased gradient oracle `g`.

## Main statements

* `TauCeti.IsSGD.of_indep_noise`: gradients perturbed by independent centred noise of variance at
  most `σ ^ 2` form such an oracle.
* `TauCeti.IsSGD.of_deterministic`, `TauCeti.IsSGD.oracle_ae_eq_gradient`: gradient descent is
  stochastic gradient descent with `σ = 0`, and conversely with `σ = 0` the oracle is almost surely
  the gradient.
* `TauCeti.condExp_eval_index_ae_eq_gradient`, `TauCeti.condExp_norm_eval_index_sub_gradient_sq`:
  when the gradient is a finite average of Lipschitz maps, the map selected by an independent
  random index is conditionally unbiased, with conditional variance exactly the spread of the maps.
* `TauCeti.IsSGD.of_indep_index`: when the gradient is a finite average of Lipschitz maps with
  spread at most `σ ^ 2` along the iterates, the map selected by an independent random index forms
  such an oracle.
* `TauCeti.IsSGD.memLp_iterate`, `TauCeti.IsSGD.memLp_gradient`,
  `TauCeti.IsSGD.integrable_norm_iterate_sub_sq`, `TauCeti.IsSGD.integrable_apply_iterate`:
  integrability along the iterates.
* `TauCeti.IsSGD.condExp_norm_sub_smul_oracle_sq`: the exact conditional mean square of a step
  from a known point along a multiple of the oracle, as a squared mean plus a variance.
* `TauCeti.IsSGD.mul_measureReal_le_setIntegral_norm_oracle_sq`: a lower bound on the conditional
  variance bounds the second moment of the oracle from below on sets known in advance.
* `TauCeti.IsSGD.measureReal_noise_ge_le`: Chebyshev's inequality for the noise.
* `TauCeti.IsSGD.condExp_apply_succ_le`: the one-step bound for smooth functions.
* `TauCeti.IsSGD.condExp_norm_succ_sub_sq_le_gradientStep`: a stochastic step is, in conditional
  mean square, no further from `u` than the exact gradient step, up to `η n ^ 2 * σ ^ 2`.
* `TauCeti.IsSGD.condExp_norm_succ_sub_sq_le`: the one-step bound for convex differentiable
  functions.
* `TauCeti.sgd_nonconvex_rate`: the rate for nonconvex smooth functions.
* `TauCeti.IsSGD.condExp_norm_succ_sub_sq_le_of_strongConvexOn`,
  `TauCeti.IsSGD.integral_norm_succ_sub_sq_le_of_strongConvexOn`: the one-step bound for strongly
  convex smooth functions, conditionally and in expectation.
* `TauCeti.IsSGD.memLp_iterate_of_strongConvexOn`: for strongly convex `f` the iterates are in
  `L²` without assumptions on `x 0`.
* `TauCeti.sgd_strongConvex_constant_rate`, `TauCeti.sgd_strongConvex_rate`: the rates for strongly
  convex smooth functions with a constant step and with decreasing steps.

## References

* L. Bottou, F. E. Curtis and J. Nocedal, *Optimization methods for large-scale machine learning*,
  SIAM Rev. 60 (2018), 223–311, Lemmas 4.2 and 4.4, and Theorems 4.6 and 4.7 (rates of the same
  shape for strongly convex functions, with other constants).
* S. Ghadimi and G. Lan, *Stochastic first- and zeroth-order methods for nonconvex stochastic
  programming*, SIAM J. Optim. 23 (2013), 2341–2368, Theorem 2.1.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal Gradient RealInnerProductSpace

namespace TauCeti

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m m₀ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m₀} {f : E → ℝ} {K : ℝ≥0}
  {η : ℕ → ℝ} {σ : ℝ} {x g : ℕ → Ω → E}

/-- The process `x` is stochastic gradient descent on `f` with step sizes `η`, driven by the
gradient oracle `g`: the oracle at time `n` is square integrable, has conditional mean
`∇ f (x n)` given the past `ℱ n`, and has conditional variance at most `σ ^ 2`. -/
structure IsSGD (ℱ : Filtration ℕ m₀) (P : Measure Ω) (f : E → ℝ) (η : ℕ → ℝ) (σ : ℝ)
    (x g : ℕ → Ω → E) : Prop where
  /-- Each step moves against the oracle: `x (n + 1) = x n - η n • g n`. -/
  step : ∀ n ω, x (n + 1) ω = x n ω - η n • g n ω
  /-- The iterate `x n` is known at time `n`. -/
  adapted : StronglyAdapted ℱ x
  /-- The oracle `g n` is known at time `n + 1`. -/
  measurable_oracle : ∀ n, StronglyMeasurable[ℱ (n + 1)] (g n)
  /-- The oracle is square integrable. -/
  integrable_sq : ∀ n, Integrable (fun ω ↦ ‖g n ω‖ ^ 2) P
  /-- The oracle is conditionally unbiased. -/
  unbiased : ∀ n, P[g n | ℱ n] =ᵐ[P] fun ω ↦ ∇ f (x n ω)
  /-- The conditional variance of the oracle is at most `σ ^ 2`. -/
  variance : ∀ n, P[fun ω ↦ ‖g n ω - ∇ f (x n ω)‖ ^ 2 | ℱ n] ≤ᵐ[P] fun _ ↦ σ ^ 2

/-! ### Sampling one term of a finite average -/

section EvalIndex

variable [IsFiniteMeasure P] {ι : Type*} [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {G : ι → E → E} {L : ι → ℝ≥0} {J : Ω → ι} {p : ι → ℝ} {y : Ω → E}

/-- **A sampled term is unbiased.** Let `∇ f z = ∑ i, p i • G i z` with every `G i` Lipschitz, let
the index `J` be independent of the sub-σ-algebra `m` with `P(J = i) = p i`, and let `y` be an
integrable `m`-measurable point. Given `m`, the conditional expectation of `G J y` is `∇ f y`. -/
theorem condExp_eval_index_ae_eq_gradient (hm : m ≤ m₀) (hG : ∀ i, LipschitzWith (L i) (G i))
    (hJ : Measurable J) (hind : Indep (MeasurableSpace.comap J inferInstance) m P)
    (hlaw : ∀ i, P.real (J ⁻¹' {i}) = p i) (hgrad : ∀ z, ∇ f z = ∑ i, p i • G i z)
    (hy : StronglyMeasurable[m] y) (hy₁ : Integrable y P) :
    P[fun ω ↦ G (J ω) (y ω) | m] =ᵐ[P] fun ω ↦ ∇ f (y ω) := by
  filter_upwards [Probability.condExp_eval_ae_eq_sum_of_indep hm hJ hind
    (fun i ↦ (hG i).continuous.comp_stronglyMeasurable hy)
    fun i ↦ memLp_one_iff_integrable.1
      ((hG i).comp_memLp_of_isFiniteMeasure (memLp_one_iff_integrable.2 hy₁))] with ω hω
  simp only [hω, hgrad, hlaw]

/-- **The conditional variance of a sampled term.** Let `∇ f z = ∑ i, p i • G i z` with every
`G i` Lipschitz, let the index `J` be independent of the sub-σ-algebra `m` with `P(J = i) = p i`,
and let `y` be a square integrable `m`-measurable point. Given `m`, the conditional variance of
`G J y` is exactly the spread `∑ i, p i * ‖G i y - ∇ f y‖ ^ 2` of the terms at `y`. -/
theorem condExp_norm_eval_index_sub_gradient_sq (hm : m ≤ m₀)
    (hG : ∀ i, LipschitzWith (L i) (G i)) (hJ : Measurable J)
    (hind : Indep (MeasurableSpace.comap J inferInstance) m P)
    (hlaw : ∀ i, P.real (J ⁻¹' {i}) = p i) (hgrad : ∀ z, ∇ f z = ∑ i, p i • G i z)
    (hy : StronglyMeasurable[m] y) (hy₂ : MemLp y 2 P) :
    P[fun ω ↦ ‖G (J ω) (y ω) - ∇ f (y ω)‖ ^ 2 | m] =ᵐ[P]
      fun ω ↦ ∑ i, p i * ‖G i (y ω) - ∇ f (y ω)‖ ^ 2 := by
  have hGy (i : ι) : MemLp (fun ω ↦ G i (y ω)) 2 P := (hG i).comp_memLp_of_isFiniteMeasure hy₂
  have hcont : Continuous (∇ f) :=
    (continuous_finsetSum _ fun i _ ↦ (hG i).continuous.const_smul (p i)).congr
      fun z ↦ (hgrad z).symm
  have hgrady : MemLp (fun ω ↦ ∇ f (y ω)) 2 P := by
    simp_rw [hgrad]
    exact memLp_finsetSum _ fun i _ ↦ (hGy i).const_smul (p i)
  filter_upwards [Probability.condExp_eval_ae_eq_sum_of_indep hm hJ hind
    (h := fun i ω ↦ ‖G i (y ω) - ∇ f (y ω)‖ ^ 2)
    (fun i ↦ (((hG i).continuous.sub hcont).norm.pow 2).comp_stronglyMeasurable hy)
    fun i ↦ ((hGy i).sub hgrady).integrable_norm_pow two_ne_zero] with ω hω
  simp only [hω, hlaw, smul_eq_mul]

end EvalIndex

namespace IsSGD

/-! ### Constructing the process from its recursion -/

omit [CompleteSpace E] in
/-- The iterates `x (n + 1) = x n - η n • g n` are known at time `n` if `x 0` is known at time `0`
and `g n` is known at time `n + 1` whenever `x n` is. -/
private theorem stronglyAdapted_of_step (hstep : ∀ n ω, x (n + 1) ω = x n ω - η n • g n ω)
    (hx₀ : StronglyMeasurable[ℱ 0] (x 0))
    (hg : ∀ n, StronglyMeasurable[ℱ (n + 1)] (x n) → StronglyMeasurable[ℱ (n + 1)] (g n)) :
    StronglyAdapted ℱ x := fun n ↦ by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    have ih' := ih.mono (ℱ.mono n.le_succ)
    rw [funext (hstep n)]
    exact ih'.sub ((hg n ih').const_smul (η n))

omit [CompleteSpace E] in
/-- The iterates `x (n + 1) = x n - η n • g n` are in `L²` if `x 0` is and `g n` is whenever `x n`
is. -/
private theorem memLp_of_step (hstep : ∀ n ω, x (n + 1) ω = x n ω - η n • g n ω)
    (hx : MemLp (x 0) 2 P) (hg : ∀ n, MemLp (x n) 2 P → MemLp (g n) 2 P) (n : ℕ) :
    MemLp (x n) 2 P := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [funext (hstep n)]
    exact ih.sub ((hg n ih).const_smul (η n))

/-- **The additive noise model.** Let `∇ f` be Lipschitz and let `ξ n` be square integrable
noise, revealed at time `n + 1` and independent of the past `ℱ n`, with mean `0` and
`E[‖ξ n‖ ^ 2] ≤ σ ^ 2`. Then the recursion `x (n + 1) = x n - η n • (∇ f (x n) + ξ n)`, started
at a square integrable point known at time `0`, is stochastic gradient descent for the oracle
`∇ f (x n) + ξ n`. -/
theorem of_indep_noise [IsFiniteMeasure P] {ξ : ℕ → Ω → E} (hL : LipschitzWith K (∇ f))
    (hx₀ : StronglyMeasurable[ℱ 0] (x 0)) (hx : MemLp (x 0) 2 P)
    (hstep : ∀ n ω, x (n + 1) ω = x n ω - η n • (∇ f (x n ω) + ξ n ω))
    (hξ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ₂ : ∀ n, MemLp (ξ n) 2 P)
    (hind : ∀ n, Indep ((borel E).comap (ξ n)) (ℱ n) P)
    (hmean : ∀ n, ∫ ω, ξ n ω ∂P = 0) (hvar : ∀ n, ∫ ω, ‖ξ n ω‖ ^ 2 ∂P ≤ σ ^ 2) :
    IsSGD ℱ P f η σ x (fun n ω ↦ ∇ f (x n ω) + ξ n ω) := by
  have hadapted : StronglyAdapted ℱ x := stronglyAdapted_of_step hstep hx₀ fun n hn ↦
    (hL.continuous.comp_stronglyMeasurable hn).add (hξ n)
  have hx₂ := memLp_of_step hstep hx fun n hn ↦
    (hL.comp_memLp_of_isFiniteMeasure hn).add (hξ₂ n)
  have hξm (n : ℕ) : StronglyMeasurable[(borel E).comap (ξ n)] (ξ n) := by
    borelize E
    exact stronglyMeasurable_iff_measurable_separable.2
      ⟨comap_measurable _, (hξ n).isSeparable_range⟩
  refine ⟨hstep, hadapted, fun n ↦ ((hL.continuous.comp_stronglyMeasurable
      ((hadapted n).mono (ℱ.mono n.le_succ))).add (hξ n)),
    fun n ↦ ((hL.comp_memLp_of_isFiniteMeasure (hx₂ n)).add (hξ₂ n)).integrable_norm_pow
      two_ne_zero, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hG := (hL.comp_memLp_of_isFiniteMeasure (hx₂ n)).integrable one_le_two
    filter_upwards [condExp_add hG ((hξ₂ n).integrable one_le_two) (ℱ n),
      (hind n).condExp_ae_eq_integral (ℱ.le n) (hξm n).aestronglyMeasurable] with ω h₁ h₂
    refine h₁.trans ?_
    rw [Pi.add_apply, h₂, hmean, add_zero, condExp_of_stronglyMeasurable (ℱ.le n)
      (hL.continuous.comp_stronglyMeasurable (hadapted n)) hG]
  · simp only [add_sub_cancel_left]
    filter_upwards [(hind n).condExp_ae_eq_integral (ℱ.le n)
      ((hξm n).norm.pow 2).aestronglyMeasurable] with ω hω
    exact hω.trans_le (hvar n)

/-- **Sampling one term of a finite average.** Let the gradient of `f` be the average
`∇ f y = ∑ i, p i • G i y` of finitely many Lipschitz maps `G i` against weights `p i`, with spread
`∑ i, p i * ‖G i y - ∇ f y‖ ^ 2` almost surely at most `σ ^ 2` at every iterate `y = x n`. Let the
index `I n` be revealed at time `n + 1`, independent of the past `ℱ n`, with `P(I n = i) = p i`.
Then the recursion `x (n + 1) = x n - η n • G (I n) (x n)`, started at a square integrable point
known at time `0`, is stochastic gradient descent for the oracle `G (I n) (x n)`. For a finite sum
`f = ∑ i, p i * f i` with `G i = ∇ f i`, this is stochastic gradient descent sampling one term
per step. -/
theorem of_indep_index [IsFiniteMeasure P] {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {G : ι → E → E} {L : ι → ℝ≥0} {I : ℕ → Ω → ι} {p : ι → ℝ}
    (hG : ∀ i, LipschitzWith (L i) (G i)) (hx₀ : StronglyMeasurable[ℱ 0] (x 0))
    (hx : MemLp (x 0) 2 P) (hstep : ∀ n ω, x (n + 1) ω = x n ω - η n • G (I n ω) (x n ω))
    (hI : ∀ n, Measurable[ℱ (n + 1)] (I n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (I n) inferInstance) (ℱ n) P)
    (hlaw : ∀ n i, P.real (I n ⁻¹' {i}) = p i) (hgrad : ∀ y, ∇ f y = ∑ i, p i • G i y)
    (hvar : ∀ n, ∀ᵐ ω ∂P, ∑ i, p i * ‖G i (x n ω) - ∇ f (x n ω)‖ ^ 2 ≤ σ ^ 2) :
    IsSGD ℱ P f η σ x (fun n ω ↦ G (I n ω) (x n ω)) := by
  have hI' (n : ℕ) : Measurable (I n) := (hI n).mono (ℱ.le _) le_rfl
  have hsm (n : ℕ) (hn : StronglyMeasurable[ℱ (n + 1)] (x n)) :
      StronglyMeasurable[ℱ (n + 1)] fun ω ↦ G (I n ω) (x n ω) :=
    stronglyMeasurable_eval_of_countable (hI n)
      fun i ↦ (hG i).continuous.comp_stronglyMeasurable hn
  have hmem (n : ℕ) (hn : MemLp (x n) 2 P) : MemLp (fun ω ↦ G (I n ω) (x n ω)) 2 P :=
    memLp_eval_of_finite (hI' n).aemeasurable fun i ↦ (hG i).comp_memLp_of_isFiniteMeasure hn
  have hadapted : StronglyAdapted ℱ x := stronglyAdapted_of_step hstep hx₀ hsm
  have hx₂ := memLp_of_step hstep hx hmem
  exact ⟨hstep, hadapted, fun n ↦ hsm n ((hadapted n).mono (ℱ.mono n.le_succ)),
    fun n ↦ (hmem n (hx₂ n)).integrable_norm_pow two_ne_zero,
    fun n ↦ condExp_eval_index_ae_eq_gradient (ℱ.le n) hG (hI' n) (hind n) (hlaw n) hgrad
      (hadapted n) ((hx₂ n).integrable one_le_two),
    fun n ↦ (condExp_norm_eval_index_sub_gradient_sq (ℱ.le n) hG (hI' n) (hind n) (hlaw n) hgrad
      (hadapted n) (hx₂ n)).trans_le (hvar n)⟩

/-! ### Square integrability along the iterates -/

/-- The oracle of stochastic gradient descent is in `L²`. -/
theorem memLp_oracle (h : IsSGD ℱ P f η σ x g) (n : ℕ) : MemLp (g n) 2 P :=
  (memLp_two_iff_integrable_sq_norm
    ((h.measurable_oracle n).mono (ℱ.le _)).aestronglyMeasurable).2 (h.integrable_sq n)

/-- The gradient at the `n`-th iterate is almost everywhere measurable at time `n`, being a
conditional expectation. No continuity of the gradient is needed. -/
theorem aestronglyMeasurable_gradient (h : IsSGD ℱ P f η σ x g) (n : ℕ) :
    AEStronglyMeasurable[ℱ n] (fun ω ↦ ∇ f (x n ω)) P :=
  stronglyMeasurable_condExp.aestronglyMeasurable.congr (h.unbiased n)

/-- The gradients along stochastic gradient descent are in `L²`. -/
theorem memLp_gradient (h : IsSGD ℱ P f η σ x g) (n : ℕ) :
    MemLp (fun ω ↦ ∇ f (x n ω)) 2 P :=
  ((h.memLp_oracle n).condExp one_le_two).ae_eq (h.unbiased n)

/-- The squared error of the oracle is integrable. -/
theorem integrable_noise_sq (h : IsSGD ℱ P f η σ x g) (n : ℕ) :
    Integrable (fun ω ↦ ‖g n ω - ∇ f (x n ω)‖ ^ 2) P :=
  ((h.memLp_oracle n).sub (h.memLp_gradient n)).integrable_norm_pow two_ne_zero

/-- If the starting point is in `L²`, for instance deterministic on a finite measure space, then
so is every iterate. -/
theorem memLp_iterate (h : IsSGD ℱ P f η σ x g) (hx : MemLp (x 0) 2 P) (n : ℕ) :
    MemLp (x n) 2 P :=
  memLp_of_step h.step hx (fun n _ ↦ h.memLp_oracle n) n

/-- The squared distance of an iterate started in `L²` to a fixed point is integrable. -/
theorem integrable_norm_iterate_sub_sq [IsFiniteMeasure P] (h : IsSGD ℱ P f η σ x g)
    (hx : MemLp (x 0) 2 P) (u : E) (n : ℕ) :
    Integrable (fun ω ↦ ‖x n ω - u‖ ^ 2) P :=
  ((h.memLp_iterate hx n).sub (memLp_const u)).integrable_norm_pow two_ne_zero

/-- The values of a `K`-smooth function along stochastic gradient descent started in `L²` are
integrable. -/
theorem integrable_apply_iterate [IsFiniteMeasure P] (h : IsSGD ℱ P f η σ x g)
    (hf : LipschitzSmoothWith ℝ K f) (hx : MemLp (x 0) 2 P) (n : ℕ) :
    Integrable (fun ω ↦ f (x n ω)) P :=
  hf.integrable_comp (h.memLp_iterate hx n)

/-- **Deterministic iterations.** A deterministic sequence with
`y (n + 1) = y n - η n • ∇ f (y n)`, that is gradient descent with step sizes `η n`, is stochastic
gradient descent driven by the exact oracle `∇ f (y n)` with variance bound `σ = 0`, on any finite
measure space and for any filtration. -/
theorem of_deterministic [IsFiniteMeasure P] {y : ℕ → E}
    (hy : ∀ n, y (n + 1) = y n - η n • ∇ f (y n)) :
    IsSGD ℱ P f η 0 (fun n _ ↦ y n) fun n _ ↦ ∇ f (y n) where
  step n _ := hy n
  adapted _ := stronglyMeasurable_const
  measurable_oracle _ := stronglyMeasurable_const
  integrable_sq _ := integrable_const _
  unbiased n := .of_eq (condExp_const (ℱ.le n) _)
  variance n := by
    simp only [sub_self, norm_zero]
    rw [condExp_const (ℱ.le n)]

/-- **Variance zero.** If the conditional variance of the oracle is at most `0`, the oracle is
almost surely the exact gradient `∇ f (x n)`, so that each step is almost surely a gradient step. -/
theorem oracle_ae_eq_gradient [SigmaFiniteFiltration P ℱ] (h : IsSGD ℱ P f η 0 x g) (n : ℕ) :
    g n =ᵐ[P] fun ω ↦ ∇ f (x n ω) := by
  have hint : ∫ ω, ‖g n ω - ∇ f (x n ω)‖ ^ 2 ∂P = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [← integral_condExp (ℱ.le n)]
    exact integral_nonpos_of_ae <| (h.variance n).trans_eq <| .of_eq <| funext fun _ ↦ by simp
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (h.integrable_noise_sq n)).1 hint] with ω hω
  simpa [sub_eq_zero] using hω

/-! ### One-step bounds -/

/-- **Conditional bias–variance splitting.** For a square integrable point `y` known at time `n`
and a real `c`, the conditional mean square of `y - c • g n` is exactly the squared norm of its
conditional mean `y - c • ∇ f (x n)` plus `c ^ 2` times the conditional variance of the oracle. -/
theorem condExp_norm_sub_smul_oracle_sq [IsFiniteMeasure P] (h : IsSGD ℱ P f η σ x g)
    (n : ℕ) {y : Ω → E} (hy : AEStronglyMeasurable[ℱ n] y P) (hy₂ : MemLp y 2 P) (c : ℝ) :
    P[fun ω ↦ ‖y ω - c • g n ω‖ ^ 2 | ℱ n] =ᵐ[P] fun ω ↦
      ‖y ω - c • ∇ f (x n ω)‖ ^ 2 +
        c ^ 2 * P[fun ω ↦ ‖g n ω - ∇ f (x n ω)‖ ^ 2 | ℱ n] ω := by
  have hcg : MemLp (fun ω ↦ c • g n ω) 2 P := (h.memLp_oracle n).const_smul c
  have hmean : P[fun ω ↦ c • g n ω | ℱ n] =ᵐ[P] fun ω ↦ c • ∇ f (x n ω) := by
    filter_upwards [condExp_smul (μ := P) c (g n) (ℱ n), h.unbiased n] with ω h₁ h₂
    exact h₁.trans (by rw [Pi.smul_apply, h₂])
  have hvar : (fun ω ↦ ‖P[fun ω ↦ c • g n ω | ℱ n] ω - c • g n ω‖ ^ 2) =ᵐ[P]
      c ^ 2 • fun ω ↦ ‖g n ω - ∇ f (x n ω)‖ ^ 2 := by
    filter_upwards [hmean] with ω hω
    rw [hω, norm_sub_rev, ← smul_sub]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Pi.smul_apply, smul_eq_mul]
  filter_upwards [MeasureTheory.condExp_norm_sub_sq_ae_eq_add_condExp (ℱ.le n) hy hy₂ hcg,
    hmean, condExp_congr_ae (m := ℱ n) hvar,
    condExp_smul (μ := P) (c ^ 2) (fun ω ↦ ‖g n ω - ∇ f (x n ω)‖ ^ 2) (ℱ n)] with ω h₁ h₂ h₃ h₄
  simp only [Pi.smul_apply, smul_eq_mul] at h₄
  rw [h₁, h₂, h₃, h₄]

/-- The conditional second moment of the oracle is at most the squared norm of the gradient plus
`σ ^ 2`. -/
theorem condExp_norm_oracle_sq_le [IsFiniteMeasure P] (h : IsSGD ℱ P f η σ x g) (n : ℕ) :
    P[fun ω ↦ ‖g n ω‖ ^ 2 | ℱ n] ≤ᵐ[P] fun ω ↦ ‖∇ f (x n ω)‖ ^ 2 + σ ^ 2 := by
  have hsplit := h.condExp_norm_sub_smul_oracle_sq n (y := fun _ ↦ 0)
    aestronglyMeasurable_const (memLp_const 0) 1
  simp only [one_smul, zero_sub, norm_neg, one_pow, one_mul] at hsplit
  filter_upwards [hsplit, h.variance n] with ω h₁ h₂
  rw [h₁]
  gcongr

/-- **The oracle on sets known in advance.** If the conditional variance of the oracle `g n` is at
least `τ ^ 2`, then on every set `s` known at time `n` the second moment of `g n` is at least
`τ ^ 2` times the measure of `s`, by the bias-variance split. -/
theorem mul_measureReal_le_setIntegral_norm_oracle_sq [IsFiniteMeasure P] {τ : ℝ}
    (h : IsSGD ℱ P f η σ x g) {n : ℕ}
    (hvar : (fun _ ↦ τ ^ 2) ≤ᵐ[P] P[fun ω ↦ ‖g n ω - ∇ f (x n ω)‖ ^ 2 | ℱ n]) {s : Set Ω}
    (hs : MeasurableSet[ℱ n] s) :
    τ ^ 2 * P.real s ≤ ∫ ω in s, ‖g n ω‖ ^ 2 ∂P := by
  have hsplit := h.condExp_norm_sub_smul_oracle_sq n aestronglyMeasurable_const
    (memLp_const (0 : E)) 1
  simp only [zero_sub, norm_neg, one_smul, one_pow, one_mul] at hsplit
  have hcond : (fun _ ↦ τ ^ 2) ≤ᵐ[P] P[fun ω ↦ ‖g n ω‖ ^ 2 | ℱ n] := by
    filter_upwards [hsplit, hvar] with ω h₁ h₂
    rw [h₁]
    exact h₂.trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [← setIntegral_condExp (ℱ.le n) (h.integrable_sq n) hs, mul_comm, ← smul_eq_mul,
    ← setIntegral_const]
  exact setIntegral_mono_ae (integrable_const _).integrableOn integrable_condExp.integrableOn hcond

/-- **Chebyshev's inequality for the noise.** The noise `g n - ∇ f (x n)` of stochastic gradient
descent has norm at least `r > 0` only on a set of measure at most `σ ^ 2 * P(Ω) / r ^ 2`. -/
theorem measureReal_noise_ge_le [IsFiniteMeasure P] (h : IsSGD ℱ P f η σ x g) (n : ℕ) {r : ℝ}
    (hr : 0 < r) :
    P.real {ω | r ≤ ‖g n ω - ∇ f (x n ω)‖} ≤ σ ^ 2 * P.real Set.univ / r ^ 2 := by
  have hset : {ω | r ≤ ‖g n ω - ∇ f (x n ω)‖} = {ω | r ^ 2 ≤ ‖g n ω - ∇ f (x n ω)‖ ^ 2} := by
    ext ω
    simp [pow_le_pow_iff_left₀ hr.le (norm_nonneg _) two_ne_zero]
  have hint : ∫ ω, ‖g n ω - ∇ f (x n ω)‖ ^ 2 ∂P ≤ σ ^ 2 * P.real Set.univ := by
    rw [← integral_condExp (ℱ.le n), mul_comm, ← smul_eq_mul, ← integral_const]
    exact integral_mono_ae integrable_condExp (integrable_const _) (h.variance n)
  rw [hset, le_div_iff₀ (by positivity), mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    (h.integrable_noise_sq n) (r ^ 2)).trans hint

/-- **The one-step bound for smooth functions.** For a `K`-smooth `f`, and any real step size,
one step of stochastic gradient descent started in `L²` satisfies
`E[f (x (n + 1)) | ℱ n] ≤ f (x n) - η n * (1 - K * η n / 2) * ‖∇ f (x n)‖ ^ 2 +
K * η n ^ 2 * σ ^ 2 / 2`: sufficient decrease up to a variance term. -/
theorem condExp_apply_succ_le [IsFiniteMeasure P] (h : IsSGD ℱ P f η σ x g)
    (hf : LipschitzSmoothWith ℝ K f) (hx : MemLp (x 0) 2 P) (n : ℕ) :
    P[fun ω ↦ f (x (n + 1) ω) | ℱ n] ≤ᵐ[P] fun ω ↦
      f (x n ω) - η n * (1 - K * η n / 2) * ‖∇ f (x n ω)‖ ^ 2 + K * η n ^ 2 * σ ^ 2 / 2 := by
  have hfi := h.integrable_apply_iterate hf hx n
  have hin : Integrable (fun ω ↦ ⟪∇ f (x n ω), g n ω⟫) P :=
    (h.memLp_gradient n).integrable_inner (h.memLp_oracle n)
  have h₁ := hin.smul (-η n)
  have h₂ := (h.integrable_sq n).smul (K * η n ^ 2 / 2)
  -- The quadratic upper bound at `x n`, evaluated at the next iterate.
  have hle : (fun ω ↦ f (x (n + 1) ω)) ≤ᵐ[P] (fun ω ↦ f (x n ω)) +
      (-η n) • (fun ω ↦ ⟪∇ f (x n ω), g n ω⟫) +
        (K * η n ^ 2 / 2) • fun ω ↦ ‖g n ω‖ ^ 2 := .of_forall fun ω ↦ by
    have hdisp : x (n + 1) ω - x n ω = -(η n • g n ω) := by rw [h.step n ω, sub_sub_cancel_left]
    have hq := hf.le_add_inner_gradient_add (x n ω) (x (n + 1) ω)
    simp only [hdisp, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs] at hq
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hq
  have hfirst : P[fun ω ↦ f (x n ω) | ℱ n] = fun ω ↦ f (x n ω) :=
    condExp_of_stronglyMeasurable (ℱ.le n)
      (hf.differentiable.continuous.comp_stronglyMeasurable (h.adapted n)) hfi
  -- By unbiasedness the cross term has conditional mean `‖∇ f (x n)‖ ^ 2`.
  have hcross : P[fun ω ↦ ⟪∇ f (x n ω), g n ω⟫ | ℱ n] =ᵐ[P] fun ω ↦ ‖∇ f (x n ω)‖ ^ 2 := by
    filter_upwards [condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ)
      (h.aestronglyMeasurable_gradient n) hin ((h.memLp_oracle n).integrable one_le_two),
      h.unbiased n] with ω k₁ k₂
    rw [k₂, innerSL_apply_apply, real_inner_self_eq_norm_sq] at k₁
    exact k₁
  filter_upwards [condExp_mono (m := ℱ n) (h.integrable_apply_iterate hf hx (n + 1))
      ((hfi.add h₁).add h₂) hle,
    condExp_add (hfi.add h₁) h₂ (ℱ n), condExp_add hfi h₁ (ℱ n),
    condExp_smul (μ := P) (-η n) (fun ω ↦ ⟪∇ f (x n ω), g n ω⟫) (ℱ n),
    condExp_smul (μ := P) (K * η n ^ 2 / 2) (fun ω ↦ ‖g n ω‖ ^ 2) (ℱ n),
    hcross, h.condExp_norm_oracle_sq_le n] with ω k₁ k₂ k₃ k₄ k₅ k₆ k₇
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfirst] at k₂ k₃ k₄ k₅
  linear_combination k₁ + k₂ + k₃ + k₄ + k₅ - η n * k₆ +
    mul_le_mul_of_nonneg_left k₇ (by positivity : 0 ≤ K * η n ^ 2 / 2)

/-- **A stochastic step against the exact gradient step.** In conditional mean square, a step of
stochastic gradient descent started in `L²` ends no further from a point `u` than the gradient step
from `x n`, up to the variance term `η n ^ 2 * σ ^ 2`. Contraction of the gradient step, for
instance for strongly convex `f` with Lipschitz gradient and a small enough step, towards the
minimizer `u`, therefore passes to stochastic gradient descent. -/
theorem condExp_norm_succ_sub_sq_le_gradientStep [IsFiniteMeasure P] (h : IsSGD ℱ P f η σ x g)
    (hx : MemLp (x 0) 2 P) (u : E) (n : ℕ) :
    P[fun ω ↦ ‖x (n + 1) ω - u‖ ^ 2 | ℱ n] ≤ᵐ[P] fun ω ↦
      ‖gradientStep f (η n) (x n ω) - u‖ ^ 2 + η n ^ 2 * σ ^ 2 := by
  have hsplit := h.condExp_norm_sub_smul_oracle_sq n (y := fun ω ↦ x n ω - u)
    ((h.adapted n).sub stronglyMeasurable_const).aestronglyMeasurable
    ((h.memLp_iterate hx n).sub (memLp_const u)) (η n)
  simp only [sub_right_comm _ u, ← h.step] at hsplit
  filter_upwards [hsplit, h.variance n] with ω h₁ h₂
  rw [h₁, gradientStep_def]
  gcongr

/-- **The one-step bound for convex functions.** For a convex differentiable `f`, a step size
`0 ≤ η n` and any point `u`, for instance a minimizer, one step of stochastic gradient descent
started in `L²` satisfies `E[‖x (n + 1) - u‖ ^ 2 | ℱ n] ≤ ‖x n - u‖ ^ 2 -
2 * η n * (f (x n) - f u) + η n ^ 2 * (‖∇ f (x n)‖ ^ 2 + σ ^ 2)`. -/
theorem condExp_norm_succ_sub_sq_le [IsFiniteMeasure P] (h : IsSGD ℱ P f η σ x g)
    (hc : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f) (hx : MemLp (x 0) 2 P) {n : ℕ}
    (hη : 0 ≤ η n) (u : E) :
    P[fun ω ↦ ‖x (n + 1) ω - u‖ ^ 2 | ℱ n] ≤ᵐ[P] fun ω ↦
      ‖x n ω - u‖ ^ 2 - 2 * η n * (f (x n ω) - f u) +
        η n ^ 2 * (‖∇ f (x n ω)‖ ^ 2 + σ ^ 2) := by
  filter_upwards [h.condExp_norm_succ_sub_sq_le_gradientStep hx u n] with ω hω
  have htan := hc.add_le_of_hasFDerivWithinAt (Set.mem_univ (x n ω)) (Set.mem_univ u)
    (hf (x n ω)).hasFDerivAt.hasFDerivWithinAt
  rw [← inner_gradient_left] at htan
  have hdist := norm_sub_smul_sub_sq_le hη htan
  rw [gradientStep_def] at hω
  linear_combination hω + hdist

/-! ### The nonconvex rate -/

/-- The one-step bound for smooth functions in expectation: for a `K`-smooth `f`,
`E[f (x (n + 1))] ≤ E[f (x n)] - η n * (1 - K * η n / 2) * E[‖∇ f (x n)‖ ^ 2] +
K * η n ^ 2 * σ ^ 2 / 2`. -/
theorem integral_apply_succ_le [IsProbabilityMeasure P] (h : IsSGD ℱ P f η σ x g)
    (hf : LipschitzSmoothWith ℝ K f) (hx : MemLp (x 0) 2 P) (n : ℕ) :
    ∫ ω, f (x (n + 1) ω) ∂P ≤ (∫ ω, f (x n ω) ∂P) -
      η n * (1 - K * η n / 2) * (∫ ω, ‖∇ f (x n ω)‖ ^ 2 ∂P) + K * η n ^ 2 * σ ^ 2 / 2 := by
  have hfi := h.integrable_apply_iterate hf hx n
  have hG := ((h.memLp_gradient n).integrable_norm_pow two_ne_zero).const_mul
    (η n * (1 - K * η n / 2))
  have hle := integral_mono_ae integrable_condExp ((hfi.sub hG).add (integrable_const _))
    (h.condExp_apply_succ_le hf hx n)
  rw [integral_condExp (ℱ.le n)] at hle
  refine hle.trans_eq ?_
  rw [integral_add' (hfi.sub hG) (integrable_const _), integral_sub' hfi hG, integral_const_mul,
    integral_const, probReal_univ, one_smul]

/-- **The weighted nonconvex bound.** Let `f` be `K`-smooth and bounded below by `m`. If the
step sizes satisfy `0 ≤ η n` and `η n * K ≤ 1` for `n < N`, then stochastic gradient descent
started in `L²` satisfies `∑_{n < N} η n * E[‖∇ f (x n)‖ ^ 2] ≤ 2 * (E[f (x 0)] - m) +
K * σ ^ 2 * ∑_{n < N} η n ^ 2`. -/
theorem sum_mul_integral_norm_gradient_sq_le [IsProbabilityMeasure P] {m : ℝ}
    (h : IsSGD ℱ P f η σ x g) (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y)
    (hx : MemLp (x 0) 2 P) {N : ℕ} (hη : ∀ n < N, 0 ≤ η n) (hηK : ∀ n < N, η n * K ≤ 1) :
    ∑ n ∈ range N, η n * ∫ ω, ‖∇ f (x n ω)‖ ^ 2 ∂P ≤
      2 * ((∫ ω, f (x 0 ω) ∂P) - m) + K * σ ^ 2 * ∑ n ∈ range N, η n ^ 2 := by
  have hstep : ∀ n ∈ range N, η n * ∫ ω, ‖∇ f (x n ω)‖ ^ 2 ∂P ≤
      2 * ((∫ ω, f (x n ω) ∂P) - ∫ ω, f (x (n + 1) ω) ∂P) + K * σ ^ 2 * η n ^ 2 := fun n hn ↦ by
    have hn := mem_range.1 hn
    have hG : 0 ≤ ∫ ω, ‖∇ f (x n ω)‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have := mul_nonneg (mul_nonneg (hη n hn) (sub_nonneg.2 (hηK n hn))) hG
    linear_combination 2 * h.integral_apply_succ_le hf hx n + this
  have hlow : m ≤ ∫ ω, f (x N ω) ∂P := by
    simpa using integral_mono (integrable_const m) (h.integrable_apply_iterate hf hx N)
      fun ω ↦ hm (x N ω)
  refine (sum_le_sum hstep).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_range_sub', ← mul_sum]
  linarith

end IsSGD

/-- **The rate of stochastic gradient descent on a nonconvex smooth function.** Let `f` be
`K`-smooth and bounded below by `m`. With a constant step size `0 < η`, `η * K ≤ 1`, the average
expected squared gradient norm over the first `N` iterates is at most
`2 * (E[f (x 0)] - m) / (η * N) + K * η * σ ^ 2`. For a deterministic start `x 0 = x₀` the
expectation `E[f (x 0)]` is `f x₀`. -/
theorem sgd_nonconvex_rate [IsProbabilityMeasure P] {m η : ℝ}
    (h : IsSGD ℱ P f (fun _ ↦ η) σ x g) (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y)
    (hη : 0 < η) (hηK : η * K ≤ 1) (hx : MemLp (x 0) 2 P) (N : ℕ) :
    (1 / N : ℝ) * ∑ n ∈ range N, ∫ ω, ‖∇ f (x n ω)‖ ^ 2 ∂P ≤
      2 * ((∫ ω, f (x 0 ω) ∂P) - m) / (η * N) + K * η * σ ^ 2 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp only [CharP.cast_eq_zero, div_zero, zero_mul, mul_zero, zero_add]
    positivity
  have hsum := h.sum_mul_integral_norm_gradient_sq_le hf hm hx (N := N) (fun _ _ ↦ hη.le)
    fun _ _ ↦ hηK
  rw [← mul_sum, sum_const, card_range, nsmul_eq_mul] at hsum
  have : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  field_simp
  linear_combination hsum

/-! ### Strongly convex functions -/

namespace IsSGD

variable {μ : ℝ} {xstar : E}

/-- **The one-step bound for strongly convex functions.** Let `f` be `μ`-strongly convex and
`K`-smooth with `0 ≤ μ` and minimizer `xstar`. For a step size with `0 ≤ η n` and
`η n * K ≤ 1`, one step of stochastic gradient descent started in `L²` satisfies
`E[‖x (n + 1) - xstar‖ ^ 2 | ℱ n] ≤ (1 - η n * μ) * ‖x n - xstar‖ ^ 2 + η n ^ 2 * σ ^ 2`. -/
theorem condExp_norm_succ_sub_sq_le_of_strongConvexOn [IsFiniteMeasure P]
    (h : IsSGD ℱ P f η σ x g) (hμ : 0 ≤ μ) (hs : StrongConvexOn Set.univ μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hmin : ∀ y, f xstar ≤ f y) (hx : MemLp (x 0) 2 P) {n : ℕ}
    (hη : 0 ≤ η n) (hηK : η n * K ≤ 1) :
    P[fun ω ↦ ‖x (n + 1) ω - xstar‖ ^ 2 | ℱ n] ≤ᵐ[P] fun ω ↦
      (1 - η n * μ) * ‖x n ω - xstar‖ ^ 2 + η n ^ 2 * σ ^ 2 := by
  filter_upwards [h.condExp_norm_succ_sub_sq_le_gradientStep hx xstar n] with ω hω
  grw [hω, hs.norm_gradientStep_sub_sq_le hμ hf hmin hη hηK]

/-- The one-step bound for strongly convex functions in expectation:
`E[‖x (n + 1) - xstar‖ ^ 2] ≤ (1 - η n * μ) * E[‖x n - xstar‖ ^ 2] + η n ^ 2 * σ ^ 2`. -/
theorem integral_norm_succ_sub_sq_le_of_strongConvexOn [IsProbabilityMeasure P]
    (h : IsSGD ℱ P f η σ x g) (hμ : 0 ≤ μ) (hs : StrongConvexOn Set.univ μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hmin : ∀ y, f xstar ≤ f y) (hx : MemLp (x 0) 2 P) {n : ℕ}
    (hη : 0 ≤ η n) (hηK : η n * K ≤ 1) :
    ∫ ω, ‖x (n + 1) ω - xstar‖ ^ 2 ∂P ≤
      (1 - η n * μ) * (∫ ω, ‖x n ω - xstar‖ ^ 2 ∂P) + η n ^ 2 * σ ^ 2 := by
  have hD := (h.integrable_norm_iterate_sub_sq hx xstar n).const_mul (1 - η n * μ)
  have hle := integral_mono_ae integrable_condExp (hD.add (integrable_const _))
    (h.condExp_norm_succ_sub_sq_le_of_strongConvexOn hμ hs hf hmin hx hη hηK)
  rw [integral_condExp (ℱ.le n)] at hle
  refine hle.trans_eq ?_
  rw [integral_add' hD (integrable_const _), integral_const_mul, integral_const, probReal_univ,
    one_smul]

/-- For a `μ`-strongly convex differentiable function with `0 < μ`, every iterate of stochastic
gradient descent is in `L²`, with no assumption on the starting point:
`μ * ‖x n‖ ≤ ‖∇ f (x n) - ∇ f 0‖`, and the gradients are in `L²`. -/
theorem memLp_iterate_of_strongConvexOn [IsFiniteMeasure P] (h : IsSGD ℱ P f η σ x g)
    (hμ : 0 < μ) (hs : StrongConvexOn Set.univ μ f) (hf : Differentiable ℝ f) (n : ℕ) :
    MemLp (x n) 2 P := by
  have hle (y : E) : ‖y‖ ≤ ‖μ⁻¹ • (∇ f y - ∇ f 0)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hμ.le), ← div_eq_inv_mul, le_div_iff₀' hμ]
    simpa using hs.mul_norm_sub_le_norm_gradient_sub (Set.mem_univ y) (Set.mem_univ 0) (hf y)
      (hf 0)
  exact (((h.memLp_gradient n).sub (memLp_const (∇ f 0))).const_smul μ⁻¹).of_le
    ((h.adapted n).mono (ℱ.le n)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ hle (x n ω))

end IsSGD

variable {μ : ℝ} {xstar : E}

/-- **The rate of stochastic gradient descent with a constant step on a strongly convex
function.** Let `f` be `μ`-strongly convex and `K`-smooth with `0 < μ` and minimizer `xstar`.
With a constant step size `0 ≤ η`, `η * K ≤ 1`, stochastic gradient descent satisfies
`E[‖x n - xstar‖ ^ 2] ≤ (1 - η * μ) ^ n * E[‖x 0 - xstar‖ ^ 2] + η * σ ^ 2 / μ`: an upper bound by
a term decaying geometrically for `0 < η` plus the residual `η * σ ^ 2 / μ`. For `η = 0` the
bound does not decay. -/
theorem sgd_strongConvex_constant_rate [IsProbabilityMeasure P] {η : ℝ}
    (h : IsSGD ℱ P f (fun _ ↦ η) σ x g) (hμ : 0 < μ) (hs : StrongConvexOn Set.univ μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hmin : ∀ y, f xstar ≤ f y) (hη : 0 ≤ η) (hηK : η * K ≤ 1)
    (n : ℕ) :
    ∫ ω, ‖x n ω - xstar‖ ^ 2 ∂P ≤
      (1 - η * μ) ^ n * (∫ ω, ‖x 0 ω - xstar‖ ^ 2 ∂P) + η * σ ^ 2 / μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h0 (m : ℕ) (ω : Ω) : x m ω = xstar := Subsingleton.elim _ _
    simp only [h0, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, mul_zero, zero_add]
    positivity
  have hx := h.memLp_iterate_of_strongConvexOn hμ hs hf.differentiable 0
  have hq : 0 ≤ 1 - η * μ := sub_nonneg.2 <|
    (mul_le_mul_of_nonneg_left (hs.le_of_lipschitzSmoothWith hf Set.nontrivial_univ) hη).trans hηK
  induction n with
  | zero => simp only [pow_zero, one_mul, le_add_iff_nonneg_right]; positivity
  | succ n ih =>
    -- The noise floor is a fixed point of `E ↦ (1 - η * μ) * E + η ^ 2 * σ ^ 2`.
    calc ∫ ω, ‖x (n + 1) ω - xstar‖ ^ 2 ∂P
        ≤ (1 - η * μ) * (∫ ω, ‖x n ω - xstar‖ ^ 2 ∂P) + η ^ 2 * σ ^ 2 :=
          h.integral_norm_succ_sub_sq_le_of_strongConvexOn hμ.le hs hf hmin hx hη hηK
      _ ≤ (1 - η * μ) * ((1 - η * μ) ^ n * (∫ ω, ‖x 0 ω - xstar‖ ^ 2 ∂P) + η * σ ^ 2 / μ) +
          η ^ 2 * σ ^ 2 := by gcongr
      _ = _ := by field_simp; ring

/-- **The rate of stochastic gradient descent with decreasing steps on a strongly convex
function.** Let `f` be `μ`-strongly convex and `K`-smooth with `0 < μ` and minimizer `xstar`, and
let `n₀` be a natural number with `2 * K / μ ≤ n₀`. With the step sizes `2 / (μ * (n + n₀))`,
stochastic gradient descent satisfies
`E[‖x n - xstar‖ ^ 2] ≤ max (n₀ * E[‖x 0 - xstar‖ ^ 2]) (4 * σ ^ 2 / μ ^ 2) / (n + n₀)`. -/
theorem sgd_strongConvex_rate [IsProbabilityMeasure P] {n₀ : ℕ}
    (h : IsSGD ℱ P f (fun n ↦ 2 / (μ * (n + n₀))) σ x g) (hμ : 0 < μ)
    (hs : StrongConvexOn Set.univ μ f) (hf : LipschitzSmoothWith ℝ K f)
    (hmin : ∀ y, f xstar ≤ f y) (hn₀ : 2 * K / μ ≤ n₀) (n : ℕ) :
    ∫ ω, ‖x n ω - xstar‖ ^ 2 ∂P ≤
      max (n₀ * ∫ ω, ‖x 0 ω - xstar‖ ^ 2 ∂P) (4 * σ ^ 2 / μ ^ 2) / (n + n₀) := by
  set v := max (n₀ * ∫ ω, ‖x 0 ω - xstar‖ ^ 2 ∂P) (4 * σ ^ 2 / μ ^ 2)
  have hη (k : ℕ) : 0 ≤ 2 / (μ * (k + n₀)) := by positivity
  have hηK (k : ℕ) : 2 / (μ * (k + n₀)) * K ≤ 1 := by
    rw [div_mul_eq_mul_div]
    exact div_le_one_of_le₀
      ((div_le_iff₀' hμ).mp (hn₀.trans (le_add_of_nonneg_left k.cast_nonneg))) (by positivity)
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h0 (m : ℕ) (ω : Ω) : x m ω = xstar := Subsingleton.elim _ _
    simp only [h0, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero]
    exact div_nonneg ((le_max_right _ _).trans' (by positivity)) (by positivity)
  have hx := h.memLp_iterate_of_strongConvexOn hμ hs hf.differentiable 0
  -- Every step satisfies `η k * μ ≤ 1`, that is, `2 ≤ k + n₀`, since `μ ≤ K`.
  have ha (k : ℕ) : 2 ≤ (k : ℝ) + n₀ := by
    have h2 : 2 ≤ 2 * K / μ := by
      rw [le_div_iff₀ hμ]
      linarith [hs.le_of_lipschitzSmoothWith hf Set.nontrivial_univ]
    linarith [k.cast_nonneg (α := ℝ)]
  have hv : 0 ≤ v := (le_max_right _ _).trans' (by positivity)
  induction n with
  | zero =>
    have h0 := ha 0
    simp only [CharP.cast_eq_zero, zero_add] at h0 ⊢
    rw [le_div_iff₀ (by linarith), mul_comm]
    exact le_max_left _ _
  | succ n ih =>
    set a : ℝ := n + n₀
    have ha2 : 2 ≤ a := ha n
    have hstep :=
      h.integral_norm_succ_sub_sq_le_of_strongConvexOn hμ.le hs hf hmin hx (hη n) (hηK n)
    have h1 : 1 - 2 / (μ * a) * μ = (a - 2) / a := by field_simp
    have h2 : (2 / (μ * a)) ^ 2 * σ ^ 2 = 4 * σ ^ 2 / μ ^ 2 / a ^ 2 := by field_simp; ring
    rw [h1, h2] at hstep
    have hw : 4 * σ ^ 2 / μ ^ 2 / a ^ 2 ≤ v / a ^ 2 := by gcongr; exact le_max_right _ _
    have : 0 ≤ (a - 2) / a := div_nonneg (by linarith) (by linarith)
    -- The bound `v / a` improves to `v * (a - 1) / a ^ 2 ≤ v / (a + 1)`.
    calc ∫ ω, ‖x (n + 1) ω - xstar‖ ^ 2 ∂P
        ≤ (a - 2) / a * (v / a) + v / a ^ 2 := by
          grw [hstep, hw, ih]
      _ ≤ v / (a + 1) := by
          rw [div_mul_div_comm, ← sq, ← add_div, div_le_div_iff₀ (by positivity)
            (by positivity)]
          nlinarith
      _ = v / (↑(n + 1) + n₀) := by rw [Nat.cast_succ, add_right_comm]

end TauCeti
