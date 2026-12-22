/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import TauCeti.Analysis.Optimization.StochasticGradientDescent
import TauCeti.Analysis.Calculus.Gradient.LocalExtr
import TauCeti.Analysis.Convex.Function.Uniform
import TauCeti.Analysis.InnerProductSpace.Lipschitz
import TauCeti.Analysis.Optimization.ConvexSmooth
import TauCeti.Probability.Martingale.RobbinsSiegmund
import TauCeti.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.MapClusterPt
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Almost sure convergence of stochastic gradient descent

Let `x` be stochastic gradient descent on `f` (`TauCeti.IsSGD`) with nonnegative step sizes `η n`
whose squares are summable, started at a square integrable point. The one-step bounds of
stochastic gradient descent are almost supermartingale inequalities, and the Robbins–Siegmund
theorem turns them into statements about almost every path.

* For a `K`-smooth `f` bounded below, `f (x n ω)` converges and
  `∑ n, η n * ‖∇ f (x n ω)‖ ^ 2 < ∞` for almost every `ω`. If moreover `∑ n, η n = ∞`, then
  `liminf ‖∇ f (x n ω)‖ = 0`. The gradient bound `‖∇ f y‖ ^ 2 ≤ 2 * K * (f y - m)` absorbs the
  steps that are too long for sufficient decrease.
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

## Main statements

* `TauCeti.IsSGD.ae_summable_mul_norm_gradient_sq`, `TauCeti.IsSGD.ae_tendsto_apply`,
  `TauCeti.IsSGD.ae_liminf_norm_gradient_eq_zero`: nonconvex smooth functions.
* `TauCeti.IsSGD.ae_summable_mul_sub`, `TauCeti.IsSGD.ae_tendsto_norm_sub`: convex smooth
  functions.
* `TauCeti.sgd_convex_ae_tendsto`: almost sure convergence to a minimizer in finite dimension.
* `TauCeti.sgd_strongConvex_ae_tendsto`: almost sure convergence for strongly convex functions.

## References

* H. Robbins and S. Monro, *A stochastic approximation method*, Ann. Math. Statist. 22 (1951),
  400–407.
* H. Robbins and D. Siegmund, *A convergence theorem for non negative almost supermartingales and
  some applications*, in *Optimizing methods in statistics*, Academic Press, 1971, 233–257,
  Section 3.
* P. L. Combettes and J.-C. Pesquet, *Stochastic quasi-Fejér block-coordinate fixed point
  iterations with random sweeping*, SIAM J. Optim. 25 (2015), 1221–1248, Proposition 2.3.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Gradient Topology

namespace TauCeti

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m₀}
  {f : E → ℝ} {K : ℝ≥0} {η : ℕ → ℝ} {σ : ℝ} {x g : ℕ → Ω → E}

/-- The Robbins–Siegmund theorem with deterministic nonnegative summable `a` and `β`: almost
surely `∑ n, ζ n ω < ∞` and `V n ω` converges. -/
private theorem ae_summable_and_tendsto_of_robbinsSiegmund_of_summable {V ζ : ℕ → Ω → ℝ}
    {a β : ℕ → ℝ} (hV : StronglyAdapted ℱ V) (hζ : StronglyAdapted ℱ ζ)
    (hV0 : ∀ n ω, 0 ≤ V n ω) (hζ0 : ∀ n ω, 0 ≤ ζ n ω) (hVi : ∀ n, Integrable (V n) P)
    (ha0 : ∀ n, 0 ≤ a n) (ha : Summable a) (hβ0 : ∀ n, 0 ≤ β n) (hβ : Summable β)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + a n) * V n ω + β n - ζ n ω) :
    ∀ᵐ ω ∂P, Summable (ζ · ω) ∧ ∃ l, Tendsto (V · ω) atTop (𝓝 l) := by
  filter_upwards [hV.ae_summable_of_robbinsSiegmund (a := fun n _ ↦ a n) (β := fun n _ ↦ β n)
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const) hζ hV0
      (fun n _ ↦ ha0 n) (fun n _ ↦ hβ0 n) hζ0 hVi hrec,
    hV.ae_tendsto_of_robbinsSiegmund (a := fun n _ ↦ a n) (β := fun n _ ↦ β n)
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const) hζ hV0
      (fun n _ ↦ ha0 n) (fun n _ ↦ hβ0 n) hζ0 hVi hrec] with ω hs ht
  exact ⟨hs ha hβ, ht ha hβ⟩

namespace IsSGD

/-! ### Nonconvex smooth functions -/

/-- The Robbins–Siegmund theorem for `V n = f (x n) - m`, with `a n = K ^ 2 * η n ^ 2`,
`β n = K * η n ^ 2 * σ ^ 2 / 2` and `ζ n = η n * ‖∇ f (x n)‖ ^ 2`. -/
private theorem ae_summable_and_tendsto_of_lipschitzSmooth (h : IsSGD ℱ P f η σ x g)
    (hf : LipschitzSmoothWith ℝ K f) {m : ℝ} (hm : ∀ y, m ≤ f y) (hx : MemLp (x 0) 2 P)
    (hη : ∀ n, 0 ≤ η n) (hsq : Summable fun n ↦ η n ^ 2) :
    ∀ᵐ ω ∂P, Summable (fun n ↦ η n * ‖∇ f (x n ω)‖ ^ 2) ∧
      ∃ l, Tendsto (fun n ↦ f (x n ω)) atTop (𝓝 l) := by
  set V : ℕ → Ω → ℝ := fun n ω ↦ f (x n ω) - m with hVdef
  -- The gradient along the iterates is replaced by its strongly measurable version, the
  -- conditional mean of the oracle.
  set ζ : ℕ → Ω → ℝ := fun n ω ↦ η n * ‖P[g n | ℱ n] ω‖ ^ 2 with hζdef
  have hV : StronglyAdapted ℱ V := fun n ↦
    (hf.differentiable.continuous.comp_stronglyMeasurable (h.adapted n)).sub
      stronglyMeasurable_const
  have hζ : StronglyAdapted ℱ ζ := fun n ↦
    (stronglyMeasurable_condExp.norm.pow 2).const_mul (η n)
  have hrec (n : ℕ) : P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦
      (1 + K ^ 2 * η n ^ 2) * V n ω + K * η n ^ 2 * σ ^ 2 / 2 - ζ n ω := by
    have hsub : P[V (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ P[fun ω ↦ f (x (n + 1) ω) | ℱ n] ω - m := by
      have := condExp_sub (h.integrable_apply_iterate hf hx (n + 1)) (integrable_const m) (ℱ n)
      rw [condExp_const (ℱ.le n)] at this
      -- `V (n + 1)` is by definition the pointwise difference `f ∘ x (n + 1) - fun _ ↦ m`.
      exact this
    filter_upwards [hsub, h.condExp_apply_succ_le hf hx n, h.unbiased n] with ω h₁ h₂ h₃
    have hG := mul_le_mul_of_nonneg_left (hf.norm_gradient_sq_le hm (x n ω))
      (by positivity : (0 : ℝ) ≤ K * η n ^ 2 / 2)
    rw [h₁]
    simp only [hVdef, hζdef, h₃]
    linear_combination h₂ + hG
  have ha : Summable fun n ↦ (K : ℝ) ^ 2 * η n ^ 2 := hsq.mul_left _
  have hβ : Summable fun n ↦ K * η n ^ 2 * σ ^ 2 / 2 :=
    (hsq.mul_left (K * σ ^ 2 / 2)).congr fun n ↦ by ring
  have hV0 (n : ℕ) (ω : Ω) : 0 ≤ V n ω := sub_nonneg.2 (hm _)
  have hVi (n : ℕ) : Integrable (V n) P :=
    (h.integrable_apply_iterate hf hx n).sub (integrable_const m)
  have hζ0 (n : ℕ) (ω : Ω) : 0 ≤ ζ n ω := mul_nonneg (hη n) (sq_nonneg _)
  filter_upwards [ae_summable_and_tendsto_of_robbinsSiegmund_of_summable hV hζ hV0 hζ0 hVi
      (fun n ↦ by positivity) ha (fun n ↦ by positivity) hβ hrec,
    ae_all_iff.2 h.unbiased] with ω ⟨hs, l, hl⟩ hu
  exact ⟨hs.congr fun n ↦ by simp only [hζdef, hu n],
    ⟨l + m, by simpa only [hVdef, sub_add_cancel] using hl.add_const m⟩⟩

/-- **Summable descent for nonconvex smooth functions.** Let `f` be `K`-smooth and bounded below,
and let the step sizes be nonnegative with `∑ n, η n ^ 2 < ∞`. Then stochastic gradient descent
started in `L²` satisfies `∑ n, η n * ‖∇ f (x n ω)‖ ^ 2 < ∞` for almost every `ω`. -/
theorem ae_summable_mul_norm_gradient_sq (h : IsSGD ℱ P f η σ x g)
    (hf : LipschitzSmoothWith ℝ K f) {m : ℝ} (hm : ∀ y, m ≤ f y) (hx : MemLp (x 0) 2 P)
    (hη : ∀ n, 0 ≤ η n) (hsq : Summable fun n ↦ η n ^ 2) :
    ∀ᵐ ω ∂P, Summable fun n ↦ η n * ‖∇ f (x n ω)‖ ^ 2 :=
  (h.ae_summable_and_tendsto_of_lipschitzSmooth hf hm hx hη hsq).mono fun _ hω ↦ hω.1

/-- Let `f` be `K`-smooth and bounded below, and let the step sizes be nonnegative with
`∑ n, η n ^ 2 < ∞`. Then along stochastic gradient descent started in `L²`, `f (x n ω)` converges
to a real limit for almost every `ω`. -/
theorem ae_tendsto_apply (h : IsSGD ℱ P f η σ x g) (hf : LipschitzSmoothWith ℝ K f) {m : ℝ}
    (hm : ∀ y, m ≤ f y) (hx : MemLp (x 0) 2 P) (hη : ∀ n, 0 ≤ η n)
    (hsq : Summable fun n ↦ η n ^ 2) :
    ∀ᵐ ω ∂P, ∃ l, Tendsto (fun n ↦ f (x n ω)) atTop (𝓝 l) :=
  (h.ae_summable_and_tendsto_of_lipschitzSmooth hf hm hx hη hsq).mono fun _ hω ↦ hω.2

/-- **Stochastic gradient descent finds approximately stationary points.** Let `f` be `K`-smooth
and bounded below, and let the step sizes satisfy the Robbins–Monro conditions `0 ≤ η n`,
`∑ n, η n = ∞` and `∑ n, η n ^ 2 < ∞`. Then along stochastic gradient descent started in `L²`,
`liminf ‖∇ f (x n ω)‖ = 0` for almost every `ω`. -/
theorem ae_liminf_norm_gradient_eq_zero (h : IsSGD ℱ P f η σ x g)
    (hf : LipschitzSmoothWith ℝ K f) {m : ℝ} (hm : ∀ y, m ≤ f y) (hx : MemLp (x 0) 2 P)
    (hη : ∀ n, 0 ≤ η n) (hdiv : ¬ Summable η) (hsq : Summable fun n ↦ η n ^ 2) :
    ∀ᵐ ω ∂P, liminf (fun n ↦ ‖∇ f (x n ω)‖) atTop = 0 := by
  filter_upwards [h.ae_summable_mul_norm_gradient_sq hf hm hx hη hsq] with ω hω
  have hfreq (ε : ℝ) (hε : 0 < ε) : ∃ᶠ n in atTop, ‖∇ f (x n ω)‖ < ε := by
    rw [← Nat.cofinite_eq_atTop]
    refine (hω.frequently_abs_lt_of_mul hdiv (pow_pos hε 2)).mono fun n hn ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _)] at hn
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 hn
  have hbdd : IsBoundedUnder (· ≥ ·) atTop fun n ↦ ‖∇ f (x n ω)‖ :=
    isBoundedUnder_of_eventually_ge (.of_forall fun _ ↦ norm_nonneg _)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · rw [zero_add]
    exact liminf_le_of_frequently_le ((hfreq ε hε).mono fun _ hn ↦ hn.le) hbdd
  · exact le_liminf_of_le (IsCoboundedUnder.of_frequently_le ((hfreq 1 one_pos).mono
      fun _ hn ↦ hn.le)) (.of_forall fun _ ↦ norm_nonneg _)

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
  have hL : LipschitzWith K (∇ f) :=
    lipschitzWith_of_norm_sub_sq_le_mul_inner_sub (hc.norm_gradient_sub_sq_le_mul_inner hf)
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
  filter_upwards [ae_summable_and_tendsto_of_robbinsSiegmund_of_summable hV hζ hV0 hζ0 hVi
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
      (Nat.cofinite_eq_atTop ▸ hs.frequently_abs_lt_of_mul hdiv hε).mono fun _ hn ↦ by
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
`∑ n, η n = ∞` and `∑ n, η n ^ 2 < ∞`. Then the iterates of stochastic gradient descent started
in `L²` converge to `xstar` almost surely. -/
theorem sgd_strongConvex_ae_tendsto {μ : ℝ} (h : IsSGD ℱ P f η σ x g) (hμ : 0 < μ)
    (hs : StrongConvexOn univ μ f) (hf : LipschitzSmoothWith ℝ K f) {xstar : E}
    (hmin : ∀ y, f xstar ≤ f y) (hx : MemLp (x 0) 2 P) (hη : ∀ n, 0 ≤ η n)
    (hdiv : ¬ Summable η) (hsq : Summable fun n ↦ η n ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ x n ω) atTop (𝓝 xstar) := by
  have hc : ConvexOn ℝ univ f := strongConvexOn_zero.mp (hs.mono hμ.le)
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
    exact (hsum.frequently_abs_lt_of_mul hdiv hε).mono fun n hn ↦
      (le_abs_self _).trans hn.le
  have hl' : l = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hl0 (sq_nonneg l))
  exact tendsto_iff_norm_sub_tendsto_zero.2 (hl' ▸ hl)

end TauCeti
