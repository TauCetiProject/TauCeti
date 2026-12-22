/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.StochasticGradientDescent
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.Probability.Martingale.RobbinsSiegmund
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Almost sure behaviour of stochastic gradient descent on smooth functions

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

## Main statements

* `TauCeti.IsSGD.condExp_apply_succ_sub_le`: the almost supermartingale inequality above.
* `TauCeti.IsSGD.summable_mul_integral_norm_gradient_sq`: `∑ η n * E[‖∇ f (x n)‖ ^ 2] < ∞`.
* `TauCeti.IsSGD.ae_summable_mul_norm_gradient_sq`: `∑ η n * ‖∇ f (x n)‖ ^ 2 < ∞` almost surely.
* `TauCeti.IsSGD.ae_frequently_norm_gradient_lt`: if also `∑ η n = ∞`, then almost surely
  `‖∇ f (x n)‖ < ε` for infinitely many `n`, for every `ε > 0`.

## References

* H. Robbins and D. Siegmund, *A convergence theorem for non negative almost supermartingales and
  some applications*, in *Optimizing methods in statistics*, Academic Press, 1971, 233–257,
  Theorem 1 (the almost supermartingale convergence theorem used here).
* L. Bottou, F. E. Curtis and J. Nocedal, *Optimization methods for large-scale machine learning*,
  SIAM Rev. 60 (2018), 223–311, Theorem 4.10 (summability of `η n * E[‖∇ f (x n)‖ ^ 2]` and its
  consequence `liminf E[‖∇ f (x n)‖ ^ 2] = 0`, for steps with `η n * K` bounded).
-/

public section

open Filter MeasureTheory
open scoped NNReal Gradient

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

end TauCeti.IsSGD
