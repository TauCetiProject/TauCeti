/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import TauCeti.Analysis.Optimization.StochasticGradientDescent
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Optimization.ConvexSmooth
import TauCeti.Analysis.Optimization.GradientDescent.StrongConvex

/-!
# Stochastic gradient descent on strongly convex smooth functions

Let `f` be `μ`-strongly convex and `K`-smooth on a real Hilbert space, with `0 ≤ μ` and minimizer
`xstar`, and let `x` be stochastic gradient descent on `f` (`TauCeti.IsSGD`) whose oracle has
conditional variance at most `σ ^ 2`, started in `L²`. A step with `0 ≤ η n` and
`η n * (μ + K) ≤ 2` contracts the conditional mean square distance to the minimizer, up to a
variance term:

`E[‖x (n + 1) - xstar‖ ^ 2 | ℱ n] ≤ (1 - η n * μ) * ‖x n - xstar‖ ^ 2 + η n ^ 2 * σ ^ 2`.

This is the contraction of the exact gradient step
(`StrongConvexOn.norm_gradientStep_sub_sq_le`) combined with the bias–variance splitting of a
stochastic step (`TauCeti.IsSGD.condExp_norm_succ_sub_sq_le_gradientStep`). Taking expectations
and unrolling the recursion gives the two classical rates in mean square, for `0 < μ`. In that
case the square integrable oracle already puts every iterate in `L²`
(`TauCeti.IsSGD.memLp_iterate_of_strongConvexOn`), so the rates assume no integrability of the
start:

* with a constant step `η`, `E[‖x n - xstar‖ ^ 2] ≤ (1 - η * μ) ^ n * E[‖x 0 - xstar‖ ^ 2] +
  η * σ ^ 2 / μ`: for `0 < η` an upper bound decaying geometrically to a noise term
  proportional to the step size, while for `η = 0` the bound does not decay;
* with the decreasing steps `η n = 2 / (μ * (n + n₀))`, where `2 * K / μ ≤ n₀`,
  `E[‖x n - xstar‖ ^ 2] ≤ max (n₀ * E[‖x 0 - xstar‖ ^ 2]) (4 * σ ^ 2 / μ ^ 2) / (n + n₀)`: the
  `O(1 / n)` rate.

For a deterministic start `x 0 = x₀` the expectation `E[‖x 0 - xstar‖ ^ 2]` is
`‖x₀ - xstar‖ ^ 2`.

## Main statements

* `TauCeti.IsSGD.condExp_norm_succ_sub_sq_le_of_strongConvexOn`: the conditional one-step bound
  above.
* `TauCeti.IsSGD.integral_norm_succ_sub_sq_le_of_strongConvexOn`: the same bound in expectation.
* `TauCeti.IsSGD.memLp_iterate_of_strongConvexOn`: for `0 < μ`, the iterates are in `L²`.
* `TauCeti.sgd_strongConvex_constant_rate`: the constant-step rate.
* `TauCeti.sgd_strongConvex_rate`: the `O(1 / n)` rate with decreasing steps.

## References

* L. Bottou, F. E. Curtis and J. Nocedal, *Optimization methods for large-scale machine learning*,
  SIAM Rev. 60 (2018), 223–311, Theorems 4.6 and 4.7 (the constant-step and decreasing-step rates
  for strongly convex objectives, there for the objective gap; the constants here, for the
  squared distance, are proved here).
-/

public section

open MeasureTheory
open scoped NNReal Gradient

namespace TauCeti

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m₀ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m₀} {f : E → ℝ} {K : ℝ≥0}
  {η : ℕ → ℝ} {μ σ : ℝ} {x g : ℕ → Ω → E} {xstar : E}

namespace IsSGD

/-- **The one-step bound for strongly convex smooth functions.** Let `f` be `μ`-strongly convex
and `K`-smooth with `0 ≤ μ` and minimizer `xstar`. A step of stochastic gradient descent started in
`L²`, with `0 ≤ η n` and `η n * (μ + K) ≤ 2`, satisfies
`E[‖x (n + 1) - xstar‖ ^ 2 | ℱ n] ≤ (1 - η n * μ) * ‖x n - xstar‖ ^ 2 + η n ^ 2 * σ ^ 2`. -/
theorem condExp_norm_succ_sub_sq_le_of_strongConvexOn [IsFiniteMeasure P]
    (h : IsSGD ℱ P f η σ x g) (hμ : 0 ≤ μ) (hs : StrongConvexOn Set.univ μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hmin : ∀ y, f xstar ≤ f y) (hx : MemLp (x 0) 2 P) {n : ℕ}
    (hη : 0 ≤ η n) (hηK : η n * (μ + K) ≤ 2) :
    P[fun ω ↦ ‖x (n + 1) ω - xstar‖ ^ 2 | ℱ n] ≤ᵐ[P] fun ω ↦
      (1 - η n * μ) * ‖x n ω - xstar‖ ^ 2 + η n ^ 2 * σ ^ 2 := by
  filter_upwards [h.condExp_norm_succ_sub_sq_le_gradientStep hx xstar n] with ω hω
  linarith [hs.norm_gradientStep_sub_sq_le hμ hf hmin hη hηK (x n ω)]

/-- **The one-step bound for strongly convex smooth functions, in expectation.** Under the
hypotheses of `TauCeti.IsSGD.condExp_norm_succ_sub_sq_le_of_strongConvexOn`, with `P` a
probability measure,
`E[‖x (n + 1) - xstar‖ ^ 2] ≤ (1 - η n * μ) * E[‖x n - xstar‖ ^ 2] + η n ^ 2 * σ ^ 2`. -/
theorem integral_norm_succ_sub_sq_le_of_strongConvexOn [IsProbabilityMeasure P]
    (h : IsSGD ℱ P f η σ x g) (hμ : 0 ≤ μ) (hs : StrongConvexOn Set.univ μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hmin : ∀ y, f xstar ≤ f y) (hx : MemLp (x 0) 2 P) {n : ℕ}
    (hη : 0 ≤ η n) (hηK : η n * (μ + K) ≤ 2) :
    ∫ ω, ‖x (n + 1) ω - xstar‖ ^ 2 ∂P ≤
      (1 - η n * μ) * (∫ ω, ‖x n ω - xstar‖ ^ 2 ∂P) + η n ^ 2 * σ ^ 2 := by
  have hi : Integrable (fun ω ↦ ‖x n ω - xstar‖ ^ 2) P :=
    ((h.memLp_iterate hx n).sub (memLp_const xstar)).integrable_norm_pow two_ne_zero
  have hle := integral_mono_ae integrable_condExp
    ((hi.const_mul (1 - η n * μ)).add (integrable_const _))
    (h.condExp_norm_succ_sub_sq_le_of_strongConvexOn hμ hs hf hmin hx hη hηK)
  rw [integral_condExp (ℱ.le n)] at hle
  refine hle.trans_eq ?_
  rw [integral_add' (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul]

/-- **Square integrability under strong convexity.** If `f` is differentiable and `μ`-strongly
convex with `0 < μ`, every iterate of stochastic gradient descent is in `L²`, since
`‖x n‖ ≤ μ⁻¹ * ‖∇ f (x n) - ∇ f 0‖` and the gradients along the iterates are in `L²`. -/
theorem memLp_iterate_of_strongConvexOn [IsFiniteMeasure P] (h : IsSGD ℱ P f η σ x g)
    (hμ : 0 < μ) (hs : StrongConvexOn Set.univ μ f) (hf : Differentiable ℝ f) (n : ℕ) :
    MemLp (x n) 2 P := by
  refine ((h.memLp_gradient n).sub (memLp_const (∇ f 0))).of_le_mul (c := μ⁻¹)
    ((h.adapted n).mono (ℱ.le n)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  -- Strong monotonicity of the gradient: `μ * ‖y‖ ^ 2 ≤ ⟪∇ f y - ∇ f 0, y⟫`.
  have hm := hs.le_inner_gradient_sub_of_differentiableAt (Set.mem_univ (x n ω))
    (Set.mem_univ 0) (hf _) (hf 0)
  rw [sub_zero] at hm
  have hle := hm.trans (real_inner_le_norm _ _)
  rw [Pi.sub_apply, inv_mul_eq_div, le_div_iff₀' hμ]
  rcases (norm_nonneg (x n ω)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by linear_combination hle) h0

end IsSGD

/-- **The constant-step rate of stochastic gradient descent on a strongly convex smooth
function.** Let `f` be `μ`-strongly convex and `K`-smooth with `0 < μ` and minimizer `xstar`.
With a constant step size `0 ≤ η`, `η * (μ + K) ≤ 2`, stochastic gradient descent satisfies
`E[‖x n - xstar‖ ^ 2] ≤ (1 - η * μ) ^ n * E[‖x 0 - xstar‖ ^ 2] + η * σ ^ 2 / μ`. As `μ ≤ K` on a
nontrivial space, the step restriction covers every `η` with `η * K ≤ 1`. -/
theorem sgd_strongConvex_constant_rate [IsProbabilityMeasure P] {η : ℝ}
    (h : IsSGD ℱ P f (fun _ ↦ η) σ x g) (hμ : 0 < μ) (hs : StrongConvexOn Set.univ μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hmin : ∀ y, f xstar ≤ f y) (hη : 0 ≤ η)
    (hηK : η * (μ + K) ≤ 2) (n : ℕ) :
    ∫ ω, ‖x n ω - xstar‖ ^ 2 ∂P ≤
      (1 - η * μ) ^ n * (∫ ω, ‖x 0 ω - xstar‖ ^ 2 ∂P) + η * σ ^ 2 / μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hz (y : E) : ‖y - xstar‖ ^ 2 = 0 := by simp [Subsingleton.elim y xstar]
    simp only [hz, integral_zero, mul_zero, zero_add]
    positivity
  -- On a nontrivial space `μ ≤ K`, so the contraction factor `1 - η * μ` is nonnegative.
  have hμK : μ ≤ (K : ℝ) := hs.le_of_lipschitzSmoothWith hf Set.nontrivial_univ
  have hq : 0 ≤ 1 - η * μ := by nlinarith [mul_le_mul_of_nonneg_left hμK hη]
  have hx := h.memLp_iterate_of_strongConvexOn hμ hs hf.differentiable 0
  induction n with
  | zero => simp only [pow_zero, one_mul, le_add_iff_nonneg_right]; positivity
  | succ n ih =>
    have hstep := h.integral_norm_succ_sub_sq_le_of_strongConvexOn hμ.le hs hf hmin hx
      (n := n) hη hηK
    have hfloor : (1 - η * μ) * (η * σ ^ 2 / μ) + η ^ 2 * σ ^ 2 = η * σ ^ 2 / μ := by
      field_simp
      ring
    rw [pow_succ']
    linarith [mul_le_mul_of_nonneg_left ih hq]

/-- **The `O(1 / n)` rate of stochastic gradient descent on a strongly convex smooth function.**
Let `f` be `μ`-strongly convex and `K`-smooth with `0 < μ` and minimizer `xstar`, and let
`n₀ : ℕ` satisfy `2 * K / μ ≤ n₀`. With the step sizes `η n = 2 / (μ * (n + n₀))`, stochastic
gradient descent satisfies
`E[‖x n - xstar‖ ^ 2] ≤ max (n₀ * E[‖x 0 - xstar‖ ^ 2]) (4 * σ ^ 2 / μ ^ 2) / (n + n₀)`. -/
theorem sgd_strongConvex_rate [IsProbabilityMeasure P] {n₀ : ℕ}
    (h : IsSGD ℱ P f (fun n ↦ 2 / (μ * (n + n₀))) σ x g) (hμ : 0 < μ)
    (hs : StrongConvexOn Set.univ μ f) (hf : LipschitzSmoothWith ℝ K f)
    (hmin : ∀ y, f xstar ≤ f y) (hn₀ : 2 * K / μ ≤ n₀) (n : ℕ) :
    ∫ ω, ‖x n ω - xstar‖ ^ 2 ∂P ≤
      max (n₀ * ∫ ω, ‖x 0 ω - xstar‖ ^ 2 ∂P) (4 * σ ^ 2 / μ ^ 2) / (n + n₀) := by
  set D := max (n₀ * ∫ ω, ‖x 0 ω - xstar‖ ^ 2 ∂P) (4 * σ ^ 2 / μ ^ 2)
  have hD : 0 ≤ D := le_max_of_le_right (by positivity)
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hz (y : E) : ‖y - xstar‖ ^ 2 = 0 := by simp [Subsingleton.elim y xstar]
    simp only [hz, integral_zero]
    positivity
  -- On a nontrivial space `μ ≤ K`, so `2 ≤ n₀`.
  have hμK : μ ≤ (K : ℝ) := hs.le_of_lipschitzSmoothWith hf Set.nontrivial_univ
  have hn₀' : 2 * K ≤ μ * n₀ := by rwa [div_le_iff₀' hμ] at hn₀
  have h2 : (2 : ℝ) ≤ n₀ := le_of_mul_le_mul_left (by nlinarith) hμ
  have hx := h.memLp_iterate_of_strongConvexOn hμ hs hf.differentiable 0
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, le_div_iff₀ (by linarith), mul_comm]
    exact le_max_left _ _
  | succ n ih =>
    set t : ℝ := n + n₀
    have ht : 2 ≤ t := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
    have hstep := h.integral_norm_succ_sub_sq_le_of_strongConvexOn hμ.le hs hf hmin hx
      (n := n) (by positivity) (by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [n.cast_nonneg (α := ℝ)])
    -- The step `2 / (μ * t)` turns the recursion into
    -- `e (n + 1) ≤ (1 - 2 / t) * e n + (4 * σ ^ 2 / μ ^ 2) / t ^ 2`.
    have hfac : 1 - 2 / (μ * t) * μ = 1 - 2 / t := by field_simp
    have hvar : (2 / (μ * t)) ^ 2 * σ ^ 2 = 4 * σ ^ 2 / μ ^ 2 / t ^ 2 := by field_simp; ring
    rw [hfac, hvar] at hstep
    have h₁ : (1 - 2 / t) * ∫ ω, ‖x n ω - xstar‖ ^ 2 ∂P ≤ (1 - 2 / t) * (D / t) :=
      mul_le_mul_of_nonneg_left ih (by rw [sub_nonneg, div_le_one (by linarith)]; exact ht)
    have h₂ : 4 * σ ^ 2 / μ ^ 2 / t ^ 2 ≤ D / t ^ 2 :=
      div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    -- `(1 - 2 / t) * (D / t) + D / t ^ 2 = D * (t - 1) / t ^ 2 ≤ D / (t + 1)`.
    have h₃ : (1 - 2 / t) * (D / t) + D / t ^ 2 ≤ D / (t + 1) := by
      have : D / (t + 1) - ((1 - 2 / t) * (D / t) + D / t ^ 2) = D / (t ^ 2 * (t + 1)) := by
        field_simp
        ring
      linarith [div_nonneg hD (by positivity : (0 : ℝ) ≤ t ^ 2 * (t + 1))]
    rw [Nat.cast_succ, add_right_comm]
    linarith

end TauCeti
