/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import TauCeti.Analysis.Optimization.StochasticGradientDescent
import TauCeti.Analysis.Calculus.Gradient.LocalExtr
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Convex.Function.Uniform
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.Probability.Martingale.RobbinsSiegmund
import TauCeti.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.MapClusterPt

/-!
# Almost sure behaviour of stochastic gradient descent

Let `f` be `K`-smooth and bounded below by `m`, and let `x` be stochastic gradient descent on `f`
(`TauCeti.IsSGD`) with step sizes `η n ≥ 0`, started in `L²`. Under the Robbins–Monro condition
`∑ η n ^ 2 < ∞`, the gap `f (x n) - m` is an almost supermartingale:

`E[f (x (n + 1)) - m | ℱ n] ≤ (1 + K ^ 2 * η n ^ 2) * (f (x n) - m) + K * η n ^ 2 * σ ^ 2 / 2 -
  η n * ‖∇ f (x n)‖ ^ 2`.

This is the one-step bound `TauCeti.IsSGD.condExp_apply_succ_le`, in which the excess
`K * η n ^ 2 / 2 * ‖∇ f (x n)‖ ^ 2` of a long step is absorbed into the factor by the gradient
bound `‖∇ f x‖ ^ 2 ≤ 2 * K * (f x - m)`. The Robbins–Siegmund theorem then shows that
`∑ η n * ‖∇ f (x n)‖ ^ 2` converges, both in expectation and almost surely, with no convexity. If
moreover `∑ η n = ∞`, then almost surely the gradient is arbitrarily small infinitely often,
that is, `liminf ‖∇ f (x n)‖ = 0`.

For a convex `K`-smooth `f` with a minimizer `u`, the squared distance to `u` is an almost
supermartingale instead:

`E[‖x (n + 1) - u‖ ^ 2 | ℱ n] ≤ (1 + K ^ 2 * η n ^ 2) * ‖x n - u‖ ^ 2 + η n ^ 2 * σ ^ 2 -
  2 * η n * (f (x n) - f u)`,

where the term `η n ^ 2 * ‖∇ f (x n)‖ ^ 2` of the one-step bound
`TauCeti.IsSGD.condExp_norm_succ_sub_sq_le` is absorbed into the factor by
`‖∇ f x‖ ≤ K * ‖x - u‖`. So along almost every path `‖x n - u‖` converges and
`∑ η n * (f (x n) - f u) < ∞`. When `∑ η n = ∞` the gap `f (x n) - f u` is then small infinitely
often, so in finite dimension a subsequence converges to a minimizer. The distance to it converges
too: almost surely the distances to all points of a countable dense set of minimizers converge, and
`MapClusterPt.tendsto_of_tendsto_dist` passes to the closure. Hence almost every path
converges to a minimizer, which may depend on the path. For a strongly convex `f`, quadratic growth
makes `∑ η n * ‖x n - u‖ ^ 2` finite, so `x n → u` almost surely, in any real Hilbert space.

## Main statements

* `TauCeti.IsSGD.condExp_apply_succ_sub_le`: the almost supermartingale inequality above.
* `TauCeti.IsSGD.summable_mul_integral_norm_gradient_sq`: `∑ η n * E[‖∇ f (x n)‖ ^ 2] < ∞`.
* `TauCeti.IsSGD.ae_summable_mul_norm_gradient_sq`: `∑ η n * ‖∇ f (x n)‖ ^ 2 < ∞` almost surely.
* `TauCeti.IsSGD.ae_frequently_norm_gradient_lt`: if also `∑ η n = ∞`, then almost surely
  `‖∇ f (x n)‖ < ε` for infinitely many `n`, for every `ε > 0`.
* `TauCeti.IsSGD.condExp_norm_succ_sub_sq_le_one_add_mul`: the almost supermartingale inequality
  of a convex smooth function.
* `TauCeti.IsSGD.ae_tendsto_norm_sub_of_convexOn`,
  `TauCeti.IsSGD.ae_summable_mul_apply_sub_of_convexOn`: for convex smooth `f`, almost surely
  `‖x n - u‖` converges and `∑ η n * (f (x n) - f u) < ∞`.
* `TauCeti.sgd_convex_ae_tendsto`: in finite dimension, almost every path converges to a
  minimizer of a convex smooth function.
* `TauCeti.sgd_strongConvex_ae_tendsto`: almost every path converges to the minimizer of a
  strongly convex smooth function.

## References

* H. Robbins and D. Siegmund, *A convergence theorem for non negative almost supermartingales and
  some applications*, in *Optimizing methods in statistics*, Academic Press, 1971, 233–257,
  Theorem 1 (the almost supermartingale convergence theorem used here).
* L. Bottou, F. E. Curtis and J. Nocedal, *Optimization methods for large-scale machine learning*,
  SIAM Rev. 60 (2018), 223–311, Theorem 4.10 (summability of `η n * E[‖∇ f (x n)‖ ^ 2]` and its
  consequence `liminf E[‖∇ f (x n)‖ ^ 2] = 0`, for steps with `η n * K` bounded).
* P. L. Combettes and J.-C. Pesquet, *Stochastic quasi-Fejér block-coordinate fixed point
  iterations with random sweeping*, SIAM J. Optim. 25 (2015), 1221–1248, Proposition 2.3
  (convergence of stochastic quasi-Fejér sequences through a countable dense subset of the target
  set).
-/

public section

open Filter MeasureTheory
open scoped NNReal Gradient Topology

namespace TauCeti.IsSGD

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m₀}
  {f : E → ℝ} {K : ℝ≥0} {η : ℕ → ℝ} {σ m : ℝ} {x g : ℕ → Ω → E}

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

/-! ### Convex functions -/

/-- **The almost supermartingale of a convex smooth function.** Let `f` be convex and `K`-smooth,
let `u` be a minimizer of `f`, and let `0 ≤ η n`. Along stochastic gradient descent started in `L²`,
the squared distance to `u` satisfies `E[‖x (n + 1) - u‖ ^ 2 | ℱ n] ≤
(1 + K ^ 2 * η n ^ 2) * ‖x n - u‖ ^ 2 + η n ^ 2 * σ ^ 2 - 2 * η n * (f (x n) - f u)`. -/
theorem condExp_norm_succ_sub_sq_le_one_add_mul (h : IsSGD ℱ P f η σ x g)
    (hc : ConvexOn ℝ Set.univ f) (hf : LipschitzSmoothWith ℝ K f) {u : E} (hu : ∀ y, f u ≤ f y)
    (hx : MemLp (x 0) 2 P) {n : ℕ} (hη : 0 ≤ η n) :
    P[fun ω ↦ ‖x (n + 1) ω - u‖ ^ 2 | ℱ n] ≤ᵐ[P] fun ω ↦
      (1 + (K : ℝ) ^ 2 * η n ^ 2) * ‖x n ω - u‖ ^ 2 + η n ^ 2 * σ ^ 2 -
        2 * η n * (f (x n ω) - f u) := by
  have hz : ∇ f u = 0 := ((isMinOn_univ_iff.2 hu).isLocalMin Filter.univ_mem).hasGradientAt_eq_zero
    hf.differentiable.differentiableAt.hasGradientAt
  filter_upwards [h.condExp_norm_succ_sub_sq_le hc hf.differentiable hx hη u] with ω hω
  -- The gradient vanishes at `u`, so `‖∇ f (x n)‖ ≤ K * ‖x n - u‖`.
  have hgrad : ‖∇ f (x n ω)‖ ≤ K * ‖x n ω - u‖ := by
    simpa [hz] using hf.lipschitzWith_gradient.norm_sub_le (x n ω) u
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgrad 2)
    (sq_nonneg (η n))
  linear_combination hω + hsq

/-- The two conclusions of the Robbins–Siegmund theorem for the squared distance to a minimizer of
a convex smooth function, before they are put in their final forms. -/
private theorem ae_tendsto_and_summable_of_convexOn (h : IsSGD ℱ P f η σ x g)
    (hc : ConvexOn ℝ Set.univ f) (hf : LipschitzSmoothWith ℝ K f) {u : E} (hu : ∀ y, f u ≤ f y)
    (hx : MemLp (x 0) 2 P) (hη : ∀ n, 0 ≤ η n) (hsq : Summable fun n ↦ η n ^ 2) :
    ∀ᵐ ω ∂P, (∃ l, Tendsto (fun n ↦ ‖x n ω - u‖ ^ 2) atTop (𝓝 l)) ∧
      Summable fun n ↦ η n * (f (x n ω) - f u) := by
  have hV : StronglyAdapted ℱ fun n ω ↦ ‖x n ω - u‖ ^ 2 := fun n ↦
    ((h.adapted n).sub stronglyMeasurable_const).norm.pow 2
  have ha : StronglyAdapted ℱ fun n (_ : Ω) ↦ (K : ℝ) ^ 2 * η n ^ 2 :=
    fun _ ↦ stronglyMeasurable_const
  have hβ : StronglyAdapted ℱ fun n (_ : Ω) ↦ η n ^ 2 * σ ^ 2 := fun _ ↦ stronglyMeasurable_const
  have hζ : StronglyAdapted ℱ fun n ω ↦ 2 * η n * (f (x n ω) - f u) := fun n ↦
    ((hf.differentiable.continuous.comp_stronglyMeasurable (h.adapted n)).sub
      stronglyMeasurable_const).const_mul _
  have hV0 : ∀ n ω, 0 ≤ ‖x n ω - u‖ ^ 2 := fun _ _ ↦ sq_nonneg _
  have hζ0 : ∀ n ω, 0 ≤ 2 * η n * (f (x n ω) - f u) := fun n ω ↦
    mul_nonneg (mul_nonneg zero_le_two (hη n)) (sub_nonneg.2 (hu _))
  have hVi : ∀ n, Integrable (fun ω ↦ ‖x n ω - u‖ ^ 2) P := fun n ↦
    ((h.memLp_iterate hx n).sub (memLp_const u)).integrable_norm_pow two_ne_zero
  have hrec := fun n ↦ h.condExp_norm_succ_sub_sq_le_one_add_mul hc hf hu hx (hη n)
  have ha0 : ∀ n (_ : Ω), 0 ≤ (K : ℝ) ^ 2 * η n ^ 2 := fun _ _ ↦ by positivity
  have hβ0 : ∀ n (_ : Ω), 0 ≤ η n ^ 2 * σ ^ 2 := fun _ _ ↦ by positivity
  filter_upwards [hV.ae_tendsto_of_robbinsSiegmund ha hβ hζ hV0 ha0 hβ0 hζ0 hVi hrec,
    hV.ae_summable_of_robbinsSiegmund ha hβ hζ hV0 ha0 hβ0 hζ0 hVi hrec] with ω h₁ h₂
  refine ⟨h₁ (hsq.mul_left _) (hsq.mul_right _), ?_⟩
  exact ((h₂ (hsq.mul_left _) (hsq.mul_right _)).mul_left (1 / 2)).congr fun n ↦ by ring

/-- **Distances to a minimizer converge.** Let `f` be convex and `K`-smooth with a minimizer `u`,
and let the step sizes satisfy `0 ≤ η n` and `∑ η n ^ 2 < ∞`. Then along almost every path of
stochastic gradient descent started in `L²`, the distance `‖x n - u‖` converges. -/
theorem ae_tendsto_norm_sub_of_convexOn (h : IsSGD ℱ P f η σ x g)
    (hc : ConvexOn ℝ Set.univ f) (hf : LipschitzSmoothWith ℝ K f) {u : E} (hu : ∀ y, f u ≤ f y)
    (hx : MemLp (x 0) 2 P) (hη : ∀ n, 0 ≤ η n) (hsq : Summable fun n ↦ η n ^ 2) :
    ∀ᵐ ω ∂P, ∃ l, Tendsto (fun n ↦ ‖x n ω - u‖) atTop (𝓝 l) := by
  filter_upwards [h.ae_tendsto_and_summable_of_convexOn hc hf hu hx hη hsq] with ω hω
  obtain ⟨l, hl⟩ := hω.1
  exact ⟨√l, by simpa only [Real.sqrt_sq_eq_abs, abs_norm] using hl.sqrt⟩

/-- **Almost sure summability of the gaps.** Let `f` be convex and `K`-smooth with a minimizer `u`,
and let the step sizes satisfy `0 ≤ η n` and `∑ η n ^ 2 < ∞`. Then along almost every path of
stochastic gradient descent started in `L²`, `∑ η n * (f (x n) - f u) < ∞`. -/
theorem ae_summable_mul_apply_sub_of_convexOn (h : IsSGD ℱ P f η σ x g)
    (hc : ConvexOn ℝ Set.univ f) (hf : LipschitzSmoothWith ℝ K f) {u : E} (hu : ∀ y, f u ≤ f y)
    (hx : MemLp (x 0) 2 P) (hη : ∀ n, 0 ≤ η n) (hsq : Summable fun n ↦ η n ^ 2) :
    ∀ᵐ ω ∂P, Summable fun n ↦ η n * (f (x n ω) - f u) := by
  filter_upwards [h.ae_tendsto_and_summable_of_convexOn hc hf hu hx hη hsq] with ω hω
  exact hω.2

end TauCeti.IsSGD

namespace TauCeti

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m₀}
  {f : E → ℝ} {K : ℝ≥0} {η : ℕ → ℝ} {σ : ℝ} {x g : ℕ → Ω → E}

/-- **Almost sure convergence of stochastic gradient descent on a convex function.** Let `f` be a
convex `K`-smooth function on a finite-dimensional real inner product space that has a minimizer,
and let the step sizes satisfy the Robbins–Monro conditions `0 ≤ η n`, `∑ η n = ∞` and
`∑ η n ^ 2 < ∞`. Then almost every path of stochastic gradient descent started in `L²` converges
to a minimizer of `f`. The minimizer may depend on the path. -/
theorem sgd_convex_ae_tendsto [FiniteDimensional ℝ E] (h : IsSGD ℱ P f η σ x g)
    (hc : ConvexOn ℝ Set.univ f) (hf : LipschitzSmoothWith ℝ K f)
    (hex : ∃ xstar, ∀ y, f xstar ≤ f y) (hx : MemLp (x 0) 2 P) (hη : ∀ n, 0 ≤ η n)
    (hdiv : ¬ Summable η) (hsq : Summable fun n ↦ η n ^ 2) :
    ∀ᵐ ω ∂P, ∃ xstar, (∀ y, f xstar ≤ f y) ∧ Tendsto (x · ω) atTop (𝓝 xstar) := by
  obtain ⟨xstar, hxstar⟩ := hex
  -- A countable dense set `D` of minimizers: the distances to its points all converge a.s.
  obtain ⟨D, hDS, hDc, hSD⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    {z : E | ∀ y, f z ≤ f y}).exists_countable_dense_subset
  have hD : ∀ᵐ ω ∂P, ∀ c ∈ D, ∃ l, Tendsto (fun n ↦ ‖x n ω - c‖) atTop (𝓝 l) :=
    (ae_ball_iff hDc).2 fun c hcD ↦ h.ae_tendsto_norm_sub_of_convexOn hc hf (hDS hcD) hx hη hsq
  filter_upwards [hD, h.ae_tendsto_norm_sub_of_convexOn hc hf hxstar hx hη hsq,
    h.ae_summable_mul_apply_sub_of_convexOn hc hf hxstar hx hη hsq] with ω hDω ⟨R, hR⟩ hsum
  -- Infinitely often the gap `f (x n) - f xstar` is small, so `f xstar` is a cluster point of
  -- `f (x n)`. The path stays in a compact ball, so this lifts to a cluster point `z` of the path
  -- with `f z = f xstar`, which is thus a minimizer.
  have hgap : MapClusterPt (f xstar) atTop (f ∘ (x · ω)) := by
    refine Metric.nhds_basis_ball.mapClusterPt_iff_frequently.2 fun ε hε ↦ ?_
    rw [← Nat.cofinite_eq_atTop]
    exact (frequently_abs_lt_of_summable_mul hdiv hsum hε).mono fun n hn ↦ by
      rwa [Metric.mem_ball, Real.dist_eq]
  obtain ⟨B, hB⟩ := hR.bddAbove_range
  obtain ⟨z, -, hclu, hfz⟩ := (isCompact_closedBall xstar B).exists_mapClusterPt_of_comp
    (.of_forall fun n ↦ by rw [Metric.mem_closedBall, dist_eq_norm]; exact hB ⟨n, rfl⟩)
    hf.differentiable.continuous.continuousOn hgap
  have hzS : ∀ y, f z ≤ f y := fun y ↦ hfz ▸ hxstar y
  exact ⟨z, hzS, hclu.tendsto_of_tendsto_dist (hSD hzS) fun c hc ↦ by
    simpa only [dist_eq_norm] using hDω c hc⟩

/-- **Almost sure convergence of stochastic gradient descent on a strongly convex function.** Let
`f` be `μ`-strongly convex with `0 < μ` and `K`-smooth on a real Hilbert space, with minimizer
`xstar`, and let the step sizes satisfy the Robbins–Monro conditions `0 ≤ η n`, `∑ η n = ∞` and
`∑ η n ^ 2 < ∞`. Then almost every path of stochastic gradient descent converges to `xstar`. No
integrability of the start is assumed: strong convexity bounds `‖x 0 - xstar‖` by
`‖∇ f (x 0)‖ / μ`, so `x 0` is in `L²` with the gradient. -/
theorem sgd_strongConvex_ae_tendsto [CompleteSpace E] {μ : ℝ} {xstar : E}
    (h : IsSGD ℱ P f η σ x g) (hμ : 0 < μ) (hs : StrongConvexOn Set.univ μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hmin : ∀ y, f xstar ≤ f y) (hη : ∀ n, 0 ≤ η n)
    (hdiv : ¬ Summable η) (hsq : Summable fun n ↦ η n ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (x · ω) atTop (𝓝 xstar) := by
  have hc : ConvexOn ℝ Set.univ f := strongConvexOn_zero.1 (hs.mono hμ.le)
  have hz : ∇ f xstar = 0 := ((isMinOn_univ_iff.2 hmin).isLocalMin univ_mem).hasGradientAt_eq_zero
    hf.differentiable.differentiableAt.hasGradientAt
  -- Strong monotonicity of the gradient gives `μ * ‖x 0 - xstar‖ ≤ ‖∇ f (x 0)‖`.
  have hx : MemLp (x 0) 2 P := by
    have hsub : MemLp (fun ω ↦ x 0 ω - xstar) 2 P := by
      refine ((h.memLp_gradient 0).const_smul μ⁻¹).of_le
        (((h.adapted 0).mono (ℱ.le 0)).aestronglyMeasurable.sub aestronglyMeasurable_const)
        (.of_forall fun ω ↦ ?_)
      rcases (norm_nonneg (x 0 ω - xstar)).eq_or_lt with h0 | h0
      · rw [← h0]
        positivity
      have hmono := (hs.le_inner_gradient_sub_of_differentiableAt (Set.mem_univ (x 0 ω))
        (Set.mem_univ xstar) (hf.differentiable _) (hf.differentiable _)).trans
        (real_inner_le_norm _ _)
      rw [hz, sub_zero] at hmono
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hμ.le), inv_mul_eq_div,
        le_div_iff₀ hμ]
      nlinarith
    have hadd := hsub.add (memLp_const xstar)
    rwa [show ((fun ω ↦ x 0 ω - xstar) + fun _ ↦ xstar) = x 0 from
      funext fun ω ↦ sub_add_cancel _ _] at hadd
  filter_upwards [h.ae_tendsto_norm_sub_of_convexOn hc hf hmin hx hη hsq,
    h.ae_summable_mul_apply_sub_of_convexOn hc hf hmin hx hη hsq] with ω ⟨l, hl⟩ hsum
  -- Quadratic growth makes `∑ η n * ‖x n - xstar‖ ^ 2` finite, so the limit `l` is `0`.
  have hgrowth : Summable fun n ↦ η n * ‖x n ω - xstar‖ ^ 2 := by
    refine (hsum.mul_left (2 / μ)).of_nonneg_of_le (fun n ↦ mul_nonneg (hη n) (sq_nonneg _))
      fun n ↦ ?_
    have hq := hs.mul_norm_sub_sq_le_sub_of_isMinOn (Set.mem_univ xstar)
      (isMinOn_univ_iff.2 hmin) (Set.mem_univ (x n ω))
    rw [norm_sub_rev] at hq
    calc η n * ‖x n ω - xstar‖ ^ 2 = 2 / μ * (η n * (μ / 2 * ‖x n ω - xstar‖ ^ 2)) := by
          field_simp
      _ ≤ 2 / μ * (η n * (f (x n ω) - f xstar)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (hη n)) (by positivity)
  have hl0 : l ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hsmall := frequently_abs_lt_of_summable_mul hdiv hgrowth (pow_pos hε 2)
    rw [Nat.cofinite_eq_atTop] at hsmall
    rw [zero_add]
    exact le_of_tendsto_of_frequently hl (hsmall.mono fun n hn ↦
      (lt_of_pow_lt_pow_left₀ 2 hε.le ((le_abs_self _).trans_lt hn)).le)
  have hl0' : l = 0 := le_antisymm hl0 (ge_of_tendsto' hl fun _ ↦ norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.2 (hl0' ▸ hl)

end TauCeti
