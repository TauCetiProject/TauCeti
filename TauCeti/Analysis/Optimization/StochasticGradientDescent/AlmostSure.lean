/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import TauCeti.Analysis.Optimization.StochasticGradientDescent
import TauCeti.Analysis.Calculus.Gradient.LocalExtr
import TauCeti.Analysis.Convex.Function.Uniform
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.Probability.Martingale.RobbinsSiegmund
import TauCeti.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.MapClusterPt
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# Almost sure convergence of stochastic gradient descent

Let `x` be stochastic gradient descent on `f` (`TauCeti.IsSGD`) with nonnegative step sizes `η n`
whose squares are summable, started at a square integrable point. The one-step bounds of
stochastic gradient descent are almost supermartingale inequalities, and the Robbins–Siegmund
theorem turns them into statements about almost every path.

* For a `K`-smooth `f` bounded below by `m`, the gap `f (x n) - m` is an almost supermartingale:

  `E[f (x (n + 1)) - m | ℱ n] ≤ (1 + K ^ 2 * η n ^ 2) * (f (x n) - m) + K * η n ^ 2 * σ ^ 2 / 2 -
    η n * ‖∇ f (x n)‖ ^ 2`.

  This is the one-step bound `TauCeti.IsSGD.condExp_apply_succ_le`, in which the excess
  `K * η n ^ 2 / 2 * ‖∇ f (x n)‖ ^ 2` of a long step is absorbed into the factor by the gradient
  bound `‖∇ f x‖ ^ 2 ≤ 2 * K * (f x - m)`. The Robbins–Siegmund theorem then shows, with no
  convexity, that `∑ η n * ‖∇ f (x n)‖ ^ 2` converges, both in expectation and almost surely,
  and that `f (x n ω)` converges for almost every `ω`. If moreover `∑ η n = ∞`, then almost
  surely the gradient is arbitrarily small infinitely often, that is, `liminf ‖∇ f (x n)‖ = 0`.
* For a convex `K`-smooth `f` and a minimizer `xstar`, `‖x n ω - xstar‖` converges and
  `∑ n, η n * (f (x n ω) - f xstar) < ∞` for almost every `ω`. Here the gradient is `K`-Lipschitz
  and vanishes at `xstar`, so `‖∇ f y‖ ≤ K * ‖y - xstar‖`.
* In finite dimension, with `∑ n, η n = ∞`, the iterates of a convex `K`-smooth `f` with a
  minimizer converge almost surely to a minimizer, which may depend on `ω`. The distances to the
  points of a countable dense set of minimizers converge simultaneously for almost every `ω`; a
  cluster point of the iterates along which `f` tends to its minimum is a minimizer, and the
  iterates converge to it.
* For a `μ`-strongly convex `K`-smooth `f` with `0 < μ` and `∑ n, η n = ∞`, the iterates converge
  almost surely to the minimizer, in any real Hilbert space: quadratic growth
  `μ / 2 * ‖y - xstar‖ ^ 2 ≤ f y - f xstar` forces the limit of `‖x n ω - xstar‖` to be `0`.
* Steps tending to `0` are needed: if `η n` does not tend to `0`, the noise `g n - ∇ f (x n)` is
  uniformly integrable in `L²` and its conditional variance is at least `τ ^ 2` with `τ ≠ 0`, then
  the iterates do not converge almost surely, for any `f`. Along a convergent path the oracles
  `g n = (η n)⁻¹ • (x n - x (n + 1))` would tend to `0` along indices with `ε ≤ |η n|`. On the
  sets where `‖∇ f (x n)‖ ≤ R`, which are known at time `n` and, by Chebyshev's inequality for the
  noise, carry half of the mass for large `R` and `n` along these indices, the second moment of
  `g n` is at least `τ ^ 2` times their measure, while Vitali's convergence theorem sends it to `0`.

## Main statements

* `TauCeti.IsSGD.condExp_apply_succ_sub_le`: the almost supermartingale inequality above.
* `TauCeti.IsSGD.summable_mul_integral_norm_gradient_sq`: `∑ η n * E[‖∇ f (x n)‖ ^ 2] < ∞`.
* `TauCeti.IsSGD.ae_summable_mul_norm_gradient_sq`: `∑ η n * ‖∇ f (x n)‖ ^ 2 < ∞` almost surely.
* `TauCeti.IsSGD.ae_tendsto_apply`: `f (x n ω)` converges for almost every `ω`.
* `TauCeti.IsSGD.ae_frequently_norm_gradient_lt`: if also `∑ η n = ∞`, then almost surely
  `‖∇ f (x n)‖ < ε` for infinitely many `n`, for every `ε > 0`.
* `TauCeti.IsSGD.ae_summable_mul_sub`, `TauCeti.IsSGD.ae_tendsto_norm_sub`: convex smooth
  functions.
* `TauCeti.sgd_convex_ae_tendsto`: almost sure convergence to a minimizer in finite dimension.
* `TauCeti.sgd_strongConvex_ae_tendsto`: almost sure convergence for strongly convex functions.
* `TauCeti.IsSGD.not_ae_tendsto_oracle_zero`: along a sequence of times at which the noise is
  nondegenerate and uniformly square integrable, the oracles do not tend to `0` almost surely.
* `TauCeti.IsSGD.not_ae_tendsto_of_not_tendsto_step`: no almost sure convergence with
  nondegenerate, uniformly square integrable noise and steps that do not tend to `0`, such as a
  constant step.

## References

* H. Robbins and S. Monro, *A stochastic approximation method*, Ann. Math. Statist. 22 (1951),
  400–407.
* H. Robbins and D. Siegmund, *A convergence theorem for non negative almost supermartingales and
  some applications*, in *Optimizing methods in statistics*, Academic Press, 1971, 233–257,
  Theorem 1 and Section 3.
* P. L. Combettes and J.-C. Pesquet, *Stochastic quasi-Fejér block-coordinate fixed point
  iterations with random sweeping*, SIAM J. Optim. 25 (2015), 1221–1248, Proposition 2.3.
* L. Bottou, F. E. Curtis and J. Nocedal, *Optimization methods for large-scale machine learning*,
  SIAM Rev. 60 (2018), 223–311, Theorem 4.10 (summability of `η n * E[‖∇ f (x n)‖ ^ 2]` and its
  consequence `liminf E[‖∇ f (x n)‖ ^ 2] = 0`, for steps with `η n * K` bounded).
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Gradient Topology

namespace TauCeti

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m₀}
  {f : E → ℝ} {K : ℝ≥0} {η : ℕ → ℝ} {σ m : ℝ} {x g : ℕ → Ω → E}

namespace IsSGD

variable [CompleteSpace E]

/-! ### Nonconvex smooth functions -/

/-- **The almost supermartingale of a smooth function.** Let `f` be `K`-smooth and bounded below by
`m`. For any real step sizes, the gap `f (x n) - m` along stochastic gradient descent started in
`L²` satisfies `E[f (x (n + 1)) - m | ℱ n] ≤ (1 + K ^ 2 * η n ^ 2) * (f (x n) - m) +
K * η n ^ 2 * σ ^ 2 / 2 - η n * ‖∇ f (x n)‖ ^ 2`. -/
theorem condExp_apply_succ_sub_le (h : IsSGD ℱ P f η σ x g) (hf : LipschitzSmoothWith ℝ K f)
    (hm : ∀ y, m ≤ f y) (hx : MemLp (x 0) 2 P) (n : ℕ) :
    P[fun ω ↦ f (x (n + 1) ω) - m | ℱ n] ≤ᵐ[P] fun ω ↦
      (1 + (K : ℝ) ^ 2 * η n ^ 2) * (f (x n ω) - m) + K * η n ^ 2 * σ ^ 2 / 2 -
        η n * ‖∇ f (x n ω)‖ ^ 2 := by
  have hsub : P[(fun ω ↦ f (x (n + 1) ω)) - fun _ ↦ m | ℱ n] =ᵐ[P]
      P[fun ω ↦ f (x (n + 1) ω) | ℱ n] - P[fun _ ↦ m | ℱ n] :=
    condExp_sub (h.integrable_apply_iterate hf hx (n + 1)) (integrable_const m) (ℱ n)
  filter_upwards [hsub, h.condExp_apply_succ_le hf hx n] with ω h₁ h₂
  rw [condExp_const (ℱ.le n)] at h₁
  -- The excess of a long step, `K * η n ^ 2 / 2 * ‖∇ f (x n)‖ ^ 2`, is at most
  -- `K ^ 2 * η n ^ 2 * (f (x n) - m)`.
  have hgrad := mul_le_mul_of_nonneg_left (hf.norm_gradient_sq_le hm (x n ω))
    (by positivity : (0 : ℝ) ≤ K * η n ^ 2 / 2)
  simp only [Pi.sub_apply] at h₁
  linear_combination h₁ + h₂ + hgrad

/-- **Summability in expectation.** Let `f` be `K`-smooth and bounded below, and let the step sizes
satisfy `0 ≤ η n` and `∑ η n ^ 2 < ∞`. Then stochastic gradient descent started in `L²` satisfies
`∑ η n * E[‖∇ f (x n)‖ ^ 2] < ∞`. -/
theorem summable_mul_integral_norm_gradient_sq (h : IsSGD ℱ P f η σ x g)
    (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y) (hx : MemLp (x 0) 2 P)
    (hη : ∀ n, 0 ≤ η n) (hsq : Summable fun n ↦ η n ^ 2) :
    Summable fun n ↦ η n * ∫ ω, ‖∇ f (x n ω)‖ ^ 2 ∂P := by
  have hrs := robbinsSiegmund_integrable (V := fun n ω ↦ f (x n ω) - m)
    (β := fun n _ ↦ K * η n ^ 2 * σ ^ 2 / 2) (ζ := fun n ω ↦ η n * ‖∇ f (x n ω)‖ ^ 2)
    (a := fun n ↦ (K : ℝ) ^ 2 * η n ^ 2)
    (fun n ↦ ((h.memLp_gradient n).aestronglyMeasurable.norm.pow 2).const_mul (η n))
    (fun n ω ↦ sub_nonneg.2 (hm _)) (fun n _ ↦ by positivity)
    (fun n ω ↦ mul_nonneg (hη n) (sq_nonneg _))
    (fun n ↦ (h.integrable_apply_iterate hf hx n).sub (integrable_const m))
    (fun n ↦ integrable_const _) (fun n ↦ by positivity) (hsq.mul_left _)
    (by simpa only [integral_const, smul_eq_mul, mul_div_assoc, mul_assoc] using
      ((hsq.mul_right (σ ^ 2 / 2)).mul_left (K : ℝ)).mul_left (P.real Set.univ))
    (h.condExp_apply_succ_sub_le hf hm hx)
  simpa only [integral_const_mul] using hrs.2.2

/-- **Almost sure summability.** Let `f` be `K`-smooth and bounded below, and let the step sizes
satisfy `0 ≤ η n` and `∑ η n ^ 2 < ∞`. Then along almost every path of stochastic gradient descent
started in `L²`, `∑ η n * ‖∇ f (x n)‖ ^ 2 < ∞`. -/
theorem ae_summable_mul_norm_gradient_sq (h : IsSGD ℱ P f η σ x g)
    (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y) (hx : MemLp (x 0) 2 P)
    (hη : ∀ n, 0 ≤ η n) (hsq : Summable fun n ↦ η n ^ 2) :
    ∀ᵐ ω ∂P, Summable fun n ↦ η n * ‖∇ f (x n ω)‖ ^ 2 := by
  refine ae_summable_of_summable_integral (fun n ↦ .of_forall fun ω ↦ ?_) (fun n ↦ ?_) ?_
  · exact mul_nonneg (hη n) (sq_nonneg _)
  · exact ((h.memLp_gradient n).integrable_norm_pow two_ne_zero).const_mul (η n)
  · simpa only [integral_const_mul] using
      h.summable_mul_integral_norm_gradient_sq hf hm hx hη hsq

/-- Let `f` be `K`-smooth and bounded below, and let the step sizes be nonnegative with
`∑ n, η n ^ 2 < ∞`. Then along stochastic gradient descent started in `L²`, `f (x n ω)` converges
to a real limit for almost every `ω`. -/
theorem ae_tendsto_apply (h : IsSGD ℱ P f η σ x g) (hf : LipschitzSmoothWith ℝ K f)
    (hm : ∀ y, m ≤ f y) (hx : MemLp (x 0) 2 P) (hη : ∀ n, 0 ≤ η n)
    (hsq : Summable fun n ↦ η n ^ 2) :
    ∀ᵐ ω ∂P, ∃ l, Tendsto (fun n ↦ f (x n ω)) atTop (𝓝 l) := by
  have hV : StronglyAdapted ℱ fun n ω ↦ f (x n ω) - m := fun n ↦
    (hf.differentiable.continuous.comp_stronglyMeasurable (h.adapted n)).sub
      stronglyMeasurable_const
  -- The gradient along the iterates is replaced by its strongly measurable version, the
  -- conditional mean of the oracle.
  have hrec (n : ℕ) : P[fun ω ↦ f (x (n + 1) ω) - m | ℱ n] ≤ᵐ[P] fun ω ↦
      (1 + (K : ℝ) ^ 2 * η n ^ 2) * (f (x n ω) - m) + K * η n ^ 2 * σ ^ 2 / 2 -
        η n * ‖P[g n | ℱ n] ω‖ ^ 2 := by
    filter_upwards [h.condExp_apply_succ_sub_le hf hm hx n, h.unbiased n] with ω h₁ h₂
    rwa [h₂]
  filter_upwards [hV.ae_summable_and_tendsto_of_robbinsSiegmund_of_summable
    (fun n ↦ (stronglyMeasurable_condExp.norm.pow 2).const_mul (η n))
    (fun n ω ↦ sub_nonneg.2 (hm _)) (fun n ω ↦ mul_nonneg (hη n) (sq_nonneg _))
    (fun n ↦ (h.integrable_apply_iterate hf hx n).sub (integrable_const m))
    (fun n ↦ by positivity) (hsq.mul_left _) (fun n ↦ by positivity)
    ((hsq.mul_left (K * σ ^ 2 / 2)).congr fun n ↦ by ring) hrec] with ω ⟨_, l, hl⟩
  exact ⟨l + m, by simpa only [sub_add_cancel] using hl.add_const m⟩

/-- **The gradient is almost surely small infinitely often.** Let `f` be `K`-smooth and bounded
below, and let the step sizes satisfy the Robbins–Monro conditions `0 ≤ η n`, `∑ η n = ∞` and
`∑ η n ^ 2 < ∞`. Then along almost every path of stochastic gradient descent started in `L²`,
`‖∇ f (x n)‖ < ε` for infinitely many `n`, for every `ε > 0`; that is,
`liminf ‖∇ f (x n)‖ = 0`. -/
theorem ae_frequently_norm_gradient_lt (h : IsSGD ℱ P f η σ x g)
    (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y) (hx : MemLp (x 0) 2 P)
    (hη : ∀ n, 0 ≤ η n) (hdiv : ¬ Summable η) (hsq : Summable fun n ↦ η n ^ 2) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∃ᶠ n in atTop, ‖∇ f (x n ω)‖ < ε := by
  filter_upwards [h.ae_summable_mul_norm_gradient_sq hf hm hx hη hsq] with ω hω ε hε
  rw [← Nat.cofinite_eq_atTop]
  refine (frequently_abs_lt_of_summable_mul hdiv hω (pow_pos hε 2)).mono fun n hn ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _)] at hn
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hn

/-! ### Convex smooth functions -/

/-- The Robbins–Siegmund theorem for `V n = ‖x n - xstar‖ ^ 2`, with `a n = K ^ 2 * η n ^ 2`,
`β n = η n ^ 2 * σ ^ 2` and `ζ n = 2 * (η n * (f (x n) - f xstar))`. -/
private theorem ae_summable_and_tendsto_of_convex (h : IsSGD ℱ P f η σ x g)
    (hc : ConvexOn ℝ univ f) (hf : LipschitzSmoothWith ℝ K f) {xstar : E}
    (hmin : ∀ y, f xstar ≤ f y) (hx : MemLp (x 0) 2 P) (hη : ∀ n, 0 ≤ η n)
    (hsq : Summable fun n ↦ η n ^ 2) :
    ∀ᵐ ω ∂P, Summable (fun n ↦ η n * (f (x n ω) - f xstar)) ∧
      ∃ l, Tendsto (fun n ↦ ‖x n ω - xstar‖) atTop (𝓝 l) := by
  set V : ℕ → Ω → ℝ := fun n ω ↦ ‖x n ω - xstar‖ ^ 2 with hVdef
  set ζ : ℕ → Ω → ℝ := fun n ω ↦ 2 * (η n * (f (x n ω) - f xstar)) with hζdef
  -- The gradient is `K`-Lipschitz and vanishes at the minimizer `xstar`.
  have hL : LipschitzWith K (∇ f) := hf.lipschitzWith_gradient
  have hz : ∇ f xstar = 0 := ((isMinOn_univ_iff.mpr hmin).isLocalMin univ_mem).hasGradientAt_eq_zero
    hf.differentiable.differentiableAt.hasGradientAt
  have hgrad (y : E) : ‖∇ f y‖ ^ 2 ≤ K ^ 2 * ‖y - xstar‖ ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa only [hz, sub_zero] using hL.norm_sub_le y xstar
  have hV : StronglyAdapted ℱ V := fun n ↦
    (((h.adapted n).sub stronglyMeasurable_const).norm.pow 2)
  have hζ : StronglyAdapted ℱ ζ := fun n ↦
    (((hf.differentiable.continuous.comp_stronglyMeasurable (h.adapted n)).sub
      stronglyMeasurable_const).const_mul (η n)).const_mul 2
  have hrec (n : ℕ) : P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦
      (1 + K ^ 2 * η n ^ 2) * V n ω + η n ^ 2 * σ ^ 2 - ζ n ω := by
    filter_upwards [h.condExp_norm_succ_sub_sq_le hc hf.differentiable hx (hη n) xstar]
      with ω hω
    simp only [hVdef, hζdef]
    linear_combination hω + mul_le_mul_of_nonneg_left (hgrad (x n ω)) (sq_nonneg (η n))
  have ha : Summable fun n ↦ (K : ℝ) ^ 2 * η n ^ 2 := hsq.mul_left _
  have hβ : Summable fun n ↦ η n ^ 2 * σ ^ 2 := hsq.mul_right _
  have hV0 (n : ℕ) (ω : Ω) : 0 ≤ V n ω := sq_nonneg _
  have hVi (n : ℕ) : Integrable (V n) P :=
    ((h.memLp_iterate hx n).sub (memLp_const xstar)).integrable_norm_pow two_ne_zero
  have hζ0 (n : ℕ) (ω : Ω) : 0 ≤ ζ n ω :=
    mul_nonneg zero_le_two (mul_nonneg (hη n) (sub_nonneg.2 (hmin _)))
  filter_upwards [hV.ae_summable_and_tendsto_of_robbinsSiegmund_of_summable hζ hV0 hζ0 hVi
    (fun n ↦ by positivity) ha (fun n ↦ by positivity) hβ hrec] with ω ⟨hs, l, hl⟩
  refine ⟨(summable_mul_left_iff two_ne_zero).1 hs, ⟨√l, ?_⟩⟩
  simpa only [hVdef, Real.sqrt_sq (norm_nonneg _)] using hl.sqrt

/-- **Summable step-size-weighted optimality gaps for convex smooth functions.** Let `f` be
convex and `K`-smooth with a minimizer `xstar`, and let the step sizes be nonnegative with
`∑ n, η n ^ 2 < ∞`. Then stochastic gradient descent started in `L²` satisfies
`∑ n, η n * (f (x n ω) - f xstar) < ∞` for almost every `ω`. -/
theorem ae_summable_mul_sub (h : IsSGD ℱ P f η σ x g) (hc : ConvexOn ℝ univ f)
    (hf : LipschitzSmoothWith ℝ K f) {xstar : E} (hmin : ∀ y, f xstar ≤ f y)
    (hx : MemLp (x 0) 2 P) (hη : ∀ n, 0 ≤ η n) (hsq : Summable fun n ↦ η n ^ 2) :
    ∀ᵐ ω ∂P, Summable fun n ↦ η n * (f (x n ω) - f xstar) :=
  (h.ae_summable_and_tendsto_of_convex hc hf hmin hx hη hsq).mono fun _ hω ↦ hω.1

/-- **Almost sure convergence of distances to a minimizer.** Let `f` be convex and `K`-smooth
with a minimizer `xstar`, and let the step sizes be nonnegative with `∑ n, η n ^ 2 < ∞`. Then
along stochastic gradient descent started in `L²`, the distance `‖x n ω - xstar‖` converges to a
real limit for almost every `ω`. -/
theorem ae_tendsto_norm_sub (h : IsSGD ℱ P f η σ x g) (hc : ConvexOn ℝ univ f)
    (hf : LipschitzSmoothWith ℝ K f) {xstar : E} (hmin : ∀ y, f xstar ≤ f y)
    (hx : MemLp (x 0) 2 P) (hη : ∀ n, 0 ≤ η n) (hsq : Summable fun n ↦ η n ^ 2) :
    ∀ᵐ ω ∂P, ∃ l, Tendsto (fun n ↦ ‖x n ω - xstar‖) atTop (𝓝 l) :=
  (h.ae_summable_and_tendsto_of_convex hc hf hmin hx hη hsq).mono fun _ hω ↦ hω.2

/-! ### Steps that do not tend to zero -/

/-- **The oracle on sets known in advance.** If the conditional variance of the oracle `g n` is at
least `τ ^ 2`, then on every set `s` known at time `n` the second moment of `g n` is at least
`τ ^ 2` times the measure of `s`, by the bias-variance split. -/
theorem mul_measureReal_le_setIntegral_norm_oracle_sq {τ : ℝ} (h : IsSGD ℱ P f η σ x g) {n : ℕ}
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
theorem measureReal_noise_ge_le (h : IsSGD ℱ P f η σ x g) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    P.real {ω | r ≤ ‖g n ω - ∇ f (x n ω)‖} ≤ σ ^ 2 * P.real univ / r ^ 2 := by
  have hset : {ω | r ≤ ‖g n ω - ∇ f (x n ω)‖} = {ω | r ^ 2 ≤ ‖g n ω - ∇ f (x n ω)‖ ^ 2} := by
    ext ω
    simp [pow_le_pow_iff_left₀ hr.le (norm_nonneg _) two_ne_zero]
  have hint : ∫ ω, ‖g n ω - ∇ f (x n ω)‖ ^ 2 ∂P ≤ σ ^ 2 * P.real univ := by
    rw [← integral_condExp (ℱ.le n), mul_comm, ← smul_eq_mul, ← integral_const]
    exact integral_mono_ae integrable_condExp (integrable_const _) (h.variance n)
  rw [hset, le_div_iff₀ (by positivity), mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    (h.integrable_noise_sq n) (r ^ 2)).trans hint

/-- Let the noise at the times `φ k` be uniformly integrable in `L²` and the oracles `g (φ k)` tend
to `0` almost surely. On sets `A k` where `‖∇ f (x (φ k))‖ ≤ R`, the oracles are dominated by the
noise plus `R`, so by Vitali's convergence theorem their norms there tend to `0` in `L²`. -/
private theorem tendsto_eLpNorm_indicator_norm_oracle (h : IsSGD ℱ P f η σ x g) {φ : ℕ → ℕ}
    (hξ : UnifIntegrable (fun k ω ↦ g (φ k) ω - ∇ f (x (φ k) ω)) 2 P) {R : ℝ} (hR : 0 ≤ R)
    {A : ℕ → Set Ω} (hA : ∀ k, MeasurableSet (A k))
    (hAR : ∀ k, ∀ᵐ ω ∂P, ω ∈ A k → ‖∇ f (x (φ k) ω)‖ ≤ R)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ g (φ k) ω) atTop (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm ((A k).indicator fun ω ↦ ‖g (φ k) ω‖) 2 P) atTop (𝓝 0) := by
  have hG (k : ℕ) : MemLp ((A k).indicator fun ω ↦ ‖g (φ k) ω‖) 2 P :=
    (h.memLp_oracle (φ k)).norm.indicator (hA k).nullMeasurableSet
  have hnorm : UnifIntegrable (fun k ω ↦ ‖g (φ k) ω - ∇ f (x (φ k) ω)‖) 2 P := by
    refine unifIntegrable_iff.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hb⟩ := unifIntegrable_iff.1 hξ ε hε
    exact ⟨δ, hδ, fun i s hs ↦ (eLpNorm_mono ((h.memLp_oracle (φ i)).sub
      (h.memLp_gradient (φ i))).aestronglyMeasurable.norm.restrict
        fun ω ↦ (norm_norm _).le).trans (hb i s hs)⟩
  have hui : UnifIntegrable (fun k ↦ (A k).indicator fun ω ↦ ‖g (φ k) ω‖) 2 P := by
    refine (hnorm.add (unifIntegrable_const one_le_two ENNReal.ofNat_ne_top
      (memLp_const R))).ae_mono (fun k ↦ (hG k).aestronglyMeasurable) fun k ↦ ?_
    filter_upwards [hAR k] with ω hω
    have hnn : 0 ≤ ‖g (φ k) ω - ∇ f (x (φ k) ω)‖ + R := add_nonneg (norm_nonneg _) hR
    simp only [eNorm_le_iff_norm_le, Pi.add_apply, Real.norm_of_nonneg hnn]
    by_cases hωA : ω ∈ A k
    · simp only [indicator_of_mem hωA, norm_norm]
      linarith [hω hωA, norm_le_insert' (g (φ k) ω) (∇ f (x (φ k) ω))]
    · simpa [indicator_of_notMem hωA] using hnn
  simpa using tendsto_Lp_finite_of_tendsto_ae one_le_two ENNReal.ofNat_ne_top
    (fun k ↦ (hG k).aestronglyMeasurable) MemLp.zero hui (by
      filter_upwards [hlim] with ω hω
      refine squeeze_zero_norm (fun k ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.1 hω)
      simpa using norm_indicator_le_norm_self (fun ω ↦ ‖g (φ k) ω‖) ω)

/-- **Nondegenerate noise keeps the oracles away from `0`.** Along a sequence of times `φ k`, let
the noise `g (φ k) - ∇ f (x (φ k))` of stochastic gradient descent be uniformly integrable in `L²`,
with conditional variance at least `τ ^ 2`, `τ ≠ 0`. Then the oracles `g (φ k)` do not tend to `0`
almost surely, whatever `f`, the steps and the noise at other times, which may vanish. On the sets
where `‖∇ f (x (φ k))‖ ≤ R`, which are known at time `φ k` and carry at least half of the mass for
large `R` and `k`, the oracle has second moment at least `τ ^ 2` times their measure, while Vitali's
convergence theorem would send it to `0`. -/
theorem not_ae_tendsto_oracle_zero [NeZero P] {τ : ℝ} {φ : ℕ → ℕ}
    (h : IsSGD ℱ P f η σ x g) (hτ : τ ≠ 0)
    (hvar : ∀ k, (fun _ ↦ τ ^ 2) ≤ᵐ[P]
      P[fun ω ↦ ‖g (φ k) ω - ∇ f (x (φ k) ω)‖ ^ 2 | ℱ (φ k)])
    (hξ : UnifIntegrable (fun k ω ↦ g (φ k) ω - ∇ f (x (φ k) ω)) 2 P) :
    ¬ ∀ᵐ ω ∂P, Tendsto (fun k ↦ g (φ k) ω) atTop (𝓝 0) := by
  intro hlim
  obtain ⟨p, hpdef, hp⟩ : ∃ p, P.real univ = p ∧ 0 < p := ⟨_, rfl, measureReal_univ_pos⟩
  -- For `R = 4 * |σ| + 1` the noise is at least `R / 2` on a set of measure at most `p / 4`.
  obtain ⟨R, hR, hcheb⟩ : ∃ R : ℝ, 0 < R ∧
      ∀ n, P.real {ω | R / 2 ≤ ‖g n ω - ∇ f (x n ω)‖} ≤ p / 4 := by
    refine ⟨4 * |σ| + 1, by positivity, fun n ↦ (h.measureReal_noise_ge_le n
      (by positivity)).trans ?_⟩
    rw [hpdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg σ, sq_abs σ]
  -- So is the oracle `g (φ k)`, for large `k`.
  have hsmall : ∀ᶠ k in atTop, P.real {ω | R / 2 ≤ ‖g (φ k) ω‖} ≤ p / 4 := by
    have hmeas := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae
      (fun k ↦ (h.memLp_oracle (φ k)).aestronglyMeasurable) hlim) (R / 2) (by positivity)
    filter_upwards [((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas).eventually_lt_const
      (by positivity : (0 : ℝ) < p / 4)] with k hk
    simpa [measureReal_def] using hk.le
  -- The sets `A k` where `‖∇ f (x (φ k))‖ ≤ R` are known at time `φ k` and have measure at least
  -- `p / 2` for large `k`, since `‖∇ f (x n)‖ ≤ ‖g n - ∇ f (x n)‖ + ‖g n‖`.
  set A : ℕ → Set Ω := fun k ↦ {ω | ‖P[g (φ k) | ℱ (φ k)] ω‖ ≤ R}
  have hA (k : ℕ) : MeasurableSet[ℱ (φ k)] (A k) :=
    measurableSet_le stronglyMeasurable_condExp.norm.measurable measurable_const
  have hlarge : ∀ᶠ k in atTop, p / 2 ≤ P.real (A k) := by
    filter_upwards [hsmall] with k hk
    have hsub : (A k)ᶜ ≤ᵐ[P] ({ω | R / 2 ≤ ‖g (φ k) ω - ∇ f (x (φ k) ω)‖} ∪
        {ω | R / 2 ≤ ‖g (φ k) ω‖} : Set Ω) := by
      filter_upwards [h.unbiased (φ k)] with ω hω hωA
      simp only [A, mem_compl_iff, mem_ofPred_eq, not_le, hω] at hωA
      by_contra hn
      simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hn
      linarith [norm_le_insert' (∇ f (x (φ k) ω)) (g (φ k) ω),
        norm_sub_rev (∇ f (x (φ k) ω)) (g (φ k) ω)]
    have := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
      (measureReal_union_le (μ := P) _ _)
    rw [← measureReal_def, measureReal_compl (ℱ.le _ _ (hA k)), hpdef] at this
    linarith [hcheb (φ k)]
  have hL2 := h.tendsto_eLpNorm_indicator_norm_oracle hξ hR.le (fun k ↦ ℱ.le _ _ (hA k))
    (fun k ↦ (h.unbiased (φ k)).mono fun ω hω hωA ↦ by simpa [A, hω] using hωA) hlim
  -- On `A k` the second moment of the oracle is at least `τ ^ 2 * p / 2`, contradicting `hL2`.
  have hle : ∀ᶠ k in atTop, ENNReal.ofReal √(τ ^ 2 * (p / 2)) ≤
      eLpNorm ((A k).indicator fun ω ↦ ‖g (φ k) ω‖) 2 P := by
    filter_upwards [hlarge] with k hk
    rw [((h.memLp_oracle (φ k)).norm.indicator (ℱ.le _ _ (hA k)).nullMeasurableSet
      ).eLpNorm_two_eq_ofReal_sqrt_integral]
    gcongr
    refine (mul_le_mul_of_nonneg_left hk (sq_nonneg τ)).trans
      ((h.mul_measureReal_le_setIntegral_norm_oracle_sq (hvar k) (hA k)).trans_eq ?_)
    rw [← integral_indicator (ℱ.le _ _ (hA k))]
    congr 1 with ω
    by_cases hω : ω ∈ A k <;> simp [hω]
  exact (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (by positivity))).not_ge (ge_of_tendsto hL2 hle)

/-- **Steps that do not tend to `0` do not give almost sure convergence.** Let the steps `η n` of
stochastic gradient descent not tend to `0`, for instance a constant step `η ≠ 0`. Let the noise
`g n - ∇ f (x n)` be uniformly integrable in `L²`, for instance almost surely bounded by a constant,
or identically distributed, and have conditional variance at least `τ ^ 2` with `τ ≠ 0`. Then it is
not true that the iterates `x n ω` converge for almost every `ω`, whatever `f`. The conditional
variance need not be constant: it may vary between `τ ^ 2` and the upper bound `σ ^ 2` of `IsSGD`.
So the condition `∑ n, η n ^ 2 < ∞` of the almost sure convergence theorems cannot be dropped in
favour of a constant step, however small. -/
theorem not_ae_tendsto_of_not_tendsto_step [NeZero P] {τ : ℝ}
    (h : IsSGD ℱ P f η σ x g) (hη : ¬ Tendsto η atTop (𝓝 0)) (hτ : τ ≠ 0)
    (hvar : ∀ n, (fun _ ↦ τ ^ 2) ≤ᵐ[P] P[fun ω ↦ ‖g n ω - ∇ f (x n ω)‖ ^ 2 | ℱ n])
    (hξ : UnifIntegrable (fun n ω ↦ g n ω - ∇ f (x n ω)) 2 P) :
    ¬ ∀ᵐ ω ∂P, ∃ l, Tendsto (fun n ↦ x n ω) atTop (𝓝 l) := by
  intro hconv
  -- Choose indices `φ k` with `ε ≤ |η (φ k)|`, for some `ε > 0`.
  obtain ⟨ε, hε, hfreq⟩ : ∃ ε > 0, ∃ᶠ n in atTop, ε ≤ |η n| := by
    simpa [Metric.tendsto_nhds, Filter.Frequently] using hη
  obtain ⟨φ, hφ, hφη⟩ := extraction_of_frequently_atTop hfreq
  -- Along a convergent path the oracles `g n = (η n)⁻¹ • (x n - x (n + 1))` tend to `0` along `φ`.
  refine h.not_ae_tendsto_oracle_zero hτ (fun k ↦ hvar (φ k)) (hξ.comp φ) ?_
  filter_upwards [hconv] with ω ⟨l, hl⟩
  have hd : Tendsto (fun n ↦ ε⁻¹ * ‖x n ω - x (n + 1) ω‖) atTop (𝓝 0) := by
    simpa using (hl.sub (hl.comp (tendsto_add_atTop_nat 1))).norm.const_mul ε⁻¹
  refine tendsto_zero_iff_norm_tendsto_zero.2
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hd.comp hφ.tendsto_atTop))
  rw [Function.comp_apply, h.step, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
    le_inv_mul_iff₀ hε]
  gcongr
  exact hφη k

end IsSGD

/-- **Almost sure convergence of stochastic gradient descent on convex functions.** Let `f` be a
convex `K`-smooth function on a finite-dimensional real inner product space that has a
minimizer, and let the step sizes satisfy the Robbins–Monro conditions `0 ≤ η n`,
`∑ n, η n = ∞` and `∑ n, η n ^ 2 < ∞`. Then for almost every `ω` the iterates `x n ω` of
stochastic gradient descent started in `L²` converge to a minimizer of `f`, which may depend
on `ω`. -/
theorem sgd_convex_ae_tendsto [FiniteDimensional ℝ E] (h : IsSGD ℱ P f η σ x g)
    (hc : ConvexOn ℝ univ f) (hf : LipschitzSmoothWith ℝ K f)
    (hex : ∃ xstar, ∀ y, f xstar ≤ f y) (hx : MemLp (x 0) 2 P) (hη : ∀ n, 0 ≤ η n)
    (hdiv : ¬ Summable η) (hsq : Summable fun n ↦ η n ^ 2) :
    ∀ᵐ ω ∂P, ∃ xstar, (∀ y, f xstar ≤ f y) ∧ Tendsto (fun n ↦ x n ω) atTop (𝓝 xstar) := by
  obtain ⟨xstar, hxstar⟩ := hex
  -- A countable dense set of minimizers, to each of which the distances converge almost surely.
  obtain ⟨D, hDc, hDS, hSD⟩ := TopologicalSpace.exists_countable_dense_subset
    {z : E | ∀ y, f z ≤ f y}
  filter_upwards [(ae_ball_iff hDc).2 fun d hd ↦ h.ae_tendsto_norm_sub hc hf (hDS hd) hx hη hsq,
    h.ae_tendsto_norm_sub hc hf hxstar hx hη hsq,
    h.ae_summable_mul_sub hc hf hxstar hx hη hsq] with ω hD hdist hs
  -- `f xstar` is a cluster point of `f (x n ω)`.
  have hcl : MapClusterPt (f xstar) atTop (f ∘ fun n ↦ x n ω) :=
    Metric.nhds_basis_ball.mapClusterPt_iff_frequently.2 fun ε hε ↦
      (Nat.cofinite_eq_atTop ▸ frequently_abs_lt_of_summable_mul hdiv hs hε).mono fun _ hn ↦ by
        rwa [Function.comp_apply, Metric.mem_ball, Real.dist_eq]
  -- The iterates are bounded, so it lifts to a cluster point `z` of the iterates, which is a
  -- minimizer; the iterates converge to it.
  obtain ⟨l, hl⟩ := hdist
  obtain ⟨R, hR⟩ := hl.bddAbove_range
  obtain ⟨z, -, hz, hfz⟩ := (isCompact_closedBall xstar R).exists_mapClusterPt_of_comp
    (.of_forall fun n ↦ mem_closedBall_iff_norm.2 (hR ⟨n, rfl⟩))
    hf.differentiable.continuous.continuousOn hcl
  have hzmin : ∀ y, f z ≤ f y := fun w ↦ hfz ▸ hxstar w
  exact ⟨z, hzmin, tendsto_of_tendsto_dist_of_mapClusterPt (D := D) (hSD hzmin)
    (fun d hd ↦ by simpa only [dist_eq_norm] using hD d hd) hz⟩

/-- **Almost sure convergence of stochastic gradient descent on strongly convex functions.** Let
`f` be `μ`-strongly convex with `0 < μ` and `K`-smooth on a real Hilbert space, with minimizer
`xstar`, and let the step sizes satisfy the Robbins–Monro conditions `0 ≤ η n`,
`∑ n, η n = ∞` and `∑ n, η n ^ 2 < ∞`. Then the iterates of stochastic gradient descent converge
to `xstar` almost surely. No integrability of the start is assumed: by strong convexity the
start is in `L²` (`TauCeti.IsSGD.memLp_iterate_of_strongConvexOn`). -/
theorem sgd_strongConvex_ae_tendsto [CompleteSpace E] {μ : ℝ} (h : IsSGD ℱ P f η σ x g) (hμ : 0 < μ)
    (hs : StrongConvexOn univ μ f) (hf : LipschitzSmoothWith ℝ K f) {xstar : E}
    (hmin : ∀ y, f xstar ≤ f y) (hη : ∀ n, 0 ≤ η n)
    (hdiv : ¬ Summable η) (hsq : Summable fun n ↦ η n ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ x n ω) atTop (𝓝 xstar) := by
  have hc : ConvexOn ℝ univ f := strongConvexOn_zero.mp (hs.mono hμ.le)
  have hx := h.memLp_iterate_of_strongConvexOn hμ hs hf.differentiable 0
  -- Quadratic growth around the minimizer.
  have hgrowth (y : E) : μ / 2 * ‖y - xstar‖ ^ 2 ≤ f y - f xstar := by
    rw [norm_sub_rev]
    exact hs.mul_norm_sub_sq_le_sub_of_isMinOn (mem_univ xstar) (isMinOn_univ_iff.mpr hmin)
      (mem_univ y)
  filter_upwards [h.ae_tendsto_norm_sub hc hf hmin hx hη hsq,
    h.ae_summable_mul_sub hc hf hmin hx hη hsq] with ω hdist hs'
  obtain ⟨l, hl⟩ := hdist
  -- `∑ n, η n * ‖x n ω - xstar‖ ^ 2 < ∞` and `∑ n, η n = ∞` force the limit `l` to vanish.
  have hsum : Summable fun n ↦ η n * ‖x n ω - xstar‖ ^ 2 := by
    refine (hs'.mul_left (2 / μ)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (hη n) (sq_nonneg _)) fun n ↦ ?_
    calc η n * ‖x n ω - xstar‖ ^ 2 = 2 / μ * (η n * (μ / 2 * ‖x n ω - xstar‖ ^ 2)) := by
          field_simp
      _ ≤ 2 / μ * (η n * (f (x n ω) - f xstar)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgrowth _) (hη n)) (by positivity)
  have hl0 : l ^ 2 ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
    rw [zero_add]
    refine le_of_tendsto_of_frequently (hl.pow 2) ?_
    rw [← Nat.cofinite_eq_atTop]
    exact (frequently_abs_lt_of_summable_mul hdiv hsum hε).mono fun n hn ↦
      (le_abs_self _).trans hn.le
  have hl' : l = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hl0 (sq_nonneg l))
  exact tendsto_iff_norm_sub_tendsto_zero.2 (hl' ▸ hl)

end TauCeti
