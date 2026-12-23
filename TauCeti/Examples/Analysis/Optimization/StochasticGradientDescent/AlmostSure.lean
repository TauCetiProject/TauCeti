/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.StochasticGradientDescent.AlmostSure
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.PSeries
import TauCeti.MeasureTheory.Function.UniformIntegrable

/-!
# Step sizes for the almost sure convergence of stochastic gradient descent

The almost sure convergence theorems for stochastic gradient descent
(`TauCeti.sgd_strongConvex_ae_tendsto`, `TauCeti.sgd_convex_ae_tendsto`,
`TauCeti.IsSGD.ae_frequently_norm_gradient_lt`) assume the Robbins–Monro conditions
`∑ n, η n = ∞` and `∑ n, η n ^ 2 < ∞` on the step sizes. These examples test both conditions.

* **Harmonic steps.** The steps `η n = 1 / (n + 1)` satisfy both: the harmonic series diverges,
  and `∑ n, η n ^ 2 = π ^ 2 / 6` by the Basel problem. With them, stochastic gradient descent
  converges almost surely to the minimizer of a strongly convex smooth function.
* **Constant steps.** A constant step `η ≠ 0` violates `∑ n, η n ^ 2 < ∞`, and the conclusion fails
  with it. On an isotropic quadratic, `∇ f y = μ • y`, for instance `f y = μ / 2 * ‖y‖ ^ 2`, with
  `|1 - η * μ| < 1` and noise bounded by `M`, the iterates stay bounded
  (`TauCeti.Examples.StochasticGradientDescent.norm_iterate_le`), and with conditional variance at
  least `τ ^ 2 > 0` they do not converge almost surely
  (`TauCeti.Examples.StochasticGradientDescent.not_ae_tendsto_of_abs_one_sub_mul_lt_one`). With
  exact conditional variance `σ ^ 2`, their second moments tend to the positive noise floor
  `η * σ ^ 2 / (μ * (2 - η * μ))`
  (`TauCeti.Examples.StochasticGradientDescent.tendsto_integral_norm_sq`).

## References

* H. Robbins and S. Monro, *A stochastic approximation method*, Ann. Math. Statist. 22 (1951),
  400–407.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Gradient Real Topology

namespace TauCeti.Examples.StochasticGradientDescent

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m₀ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m₀} {f : E → ℝ} {μ σ : ℝ}
  {x g : ℕ → Ω → E}

/-! ### Harmonic steps -/

/-- The harmonic steps `1 / (n + 1)` satisfy the Robbins–Monro conditions: their sum diverges and
the sum of their squares is `π ^ 2 / 6`. -/
example : ¬ Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∧
    HasSum (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) (π ^ 2 / 6) := by
  refine ⟨by exact_mod_cast mt (summable_nat_add_iff 1).1 Real.not_summable_one_div_natCast, ?_⟩
  simpa [div_pow] using hasSum_one_div_add_one_sq

/-- With the harmonic steps `1 / (n + 1)`, stochastic gradient descent converges almost surely to
the minimizer of a strongly convex smooth function. -/
example [IsFiniteMeasure P] {K : ℝ≥0} {xstar : E}
    (h : IsSGD ℱ P f (fun n ↦ 1 / ((n : ℝ) + 1)) σ x g) (hμ : 0 < μ)
    (hs : StrongConvexOn univ μ f) (hf : LipschitzSmoothWith ℝ K f) (hmin : ∀ y, f xstar ≤ f y) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ x n ω) atTop (𝓝 xstar) := by
  have hdiv : ¬ Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
    exact_mod_cast mt (summable_nat_add_iff 1).1 Real.not_summable_one_div_natCast
  have hsq : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) := by
    simpa [div_pow] using hasSum_one_div_add_one_sq.summable
  exact sgd_strongConvex_ae_tendsto h hμ hs hf hmin (fun n ↦ by positivity) hdiv hsq

/-! ### Constant steps -/

/-- A constant step `η ≠ 0` violates the Robbins–Monro condition `∑ n, η n ^ 2 < ∞`. -/
example {η : ℝ} (hη : η ≠ 0) : ¬ Summable (fun _ : ℕ ↦ η ^ 2) := by
  rw [summable_const_iff]
  exact pow_ne_zero 2 hη

/-- **Bounded iterates on an isotropic quadratic.** Let `∇ f y = μ • y`, and let stochastic
gradient descent with a constant step `η`, `|1 - η * μ| < 1`, have noise `g n - ∇ f (x n)` bounded
by `M` along the path of `ω`. If `‖x 0 ω‖ ≤ B`, then
`‖x n ω‖ ≤ max B (|η| * M / (1 - |1 - η * μ|))` for every `n`: each step contracts by
`|1 - η * μ|` and adds at most `|η| * M`. -/
theorem norm_iterate_le {η M B : ℝ} (h : IsSGD ℱ P f (fun _ ↦ η) σ x g)
    (hgrad : ∀ y, ∇ f y = μ • y) (hq : |1 - η * μ| < 1) {ω : Ω}
    (hM : ∀ n, ‖g n ω - ∇ f (x n ω)‖ ≤ M) (hB : ‖x 0 ω‖ ≤ B) (n : ℕ) :
    ‖x n ω‖ ≤ max B (|η| * M / (1 - |1 - η * μ|)) := by
  set q := |1 - η * μ|
  set R := max B (|η| * M / (1 - q))
  have hq₁ : 0 < 1 - q := sub_pos.2 hq
  have hR : |η| * M ≤ (1 - q) * R := (div_le_iff₀' hq₁).1 (le_max_right _ _)
  induction n with
  | zero => exact hB.trans (le_max_left _ _)
  | succ n ih =>
    have hx : x (n + 1) ω = (1 - η * μ) • x n ω - η • (g n ω - ∇ f (x n ω)) := by
      rw [h.step, hgrad, smul_sub, smul_smul, sub_smul, one_smul]
      abel
    calc ‖x (n + 1) ω‖ ≤ q * ‖x n ω‖ + |η| * M := by
          rw [hx]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          gcongr
          exact hM n
      _ ≤ q * R + (1 - q) * R := by gcongr
      _ = R := by ring

/-- **A constant step does not converge on an isotropic quadratic.** Let `∇ f y = μ • y`, let
the step `η` be constant with `|1 - η * μ| < 1`, the start almost surely bounded, and the noise
`g n - ∇ f (x n)` almost surely bounded by a constant independent of `n`, with conditional variance
at least `τ ^ 2`, `τ ≠ 0`. Then it is not true that the iterates of stochastic gradient descent
converge almost surely. When `f` is differentiable and `0 < μ`, `f` is strongly convex with
minimizer `0`, to which stochastic gradient descent with Robbins–Monro steps converges almost
surely. -/
theorem not_ae_tendsto_of_abs_one_sub_mul_lt_one [IsFiniteMeasure P] [NeZero P] {η M B τ : ℝ}
    (h : IsSGD ℱ P f (fun _ ↦ η) σ x g) (hgrad : ∀ y, ∇ f y = μ • y) (hq : |1 - η * μ| < 1)
    (hτ : τ ≠ 0)
    (hvar : ∀ n, (fun _ ↦ τ ^ 2) ≤ᵐ[P] P[fun ω ↦ ‖g n ω - ∇ f (x n ω)‖ ^ 2 | ℱ n])
    (hM : ∀ n, ∀ᵐ ω ∂P, ‖g n ω - ∇ f (x n ω)‖ ≤ M) (hB : ∀ᵐ ω ∂P, ‖x 0 ω‖ ≤ B) :
    ¬ ∀ᵐ ω ∂P, ∃ l, Tendsto (fun n ↦ x n ω) atTop (𝓝 l) := by
  have hη : η ≠ 0 := by
    rintro rfl
    simp at hq
  set R := max B (|η| * M / (1 - |1 - η * μ|))
  -- Almost surely the oracles are bounded by `|μ| * R + M`, since the iterates are bounded by `R`,
  -- so they are uniformly integrable in `L²`.
  refine h.not_ae_tendsto_of_not_tendsto_step (mt tendsto_const_nhds_iff.1 hη) hτ hvar
    ((memLp_const (|μ| * R + M)).uniformIntegrable_of_eNorm_le one_le_two ENNReal.ofNat_ne_top
      (fun n ↦ (h.memLp_oracle n).aestronglyMeasurable) fun n ↦ ?_).unifIntegrable
  filter_upwards [ae_all_iff.2 hM, hB] with ω hMω hBω
  rw [eNorm_le_iff_norm_le, Real.norm_eq_abs]
  calc ‖g n ω‖ ≤ ‖∇ f (x n ω)‖ + ‖g n ω - ∇ f (x n ω)‖ := norm_le_insert' _ _
    _ ≤ |μ| * R + M := by
      have h₁ : ‖∇ f (x n ω)‖ ≤ |μ| * R := by
        rw [hgrad, norm_smul, Real.norm_eq_abs]
        gcongr
        exact norm_iterate_le h hgrad hq hMω hBω n
      linarith [hMω n]
    _ ≤ |(|μ| * R + M)| := le_abs_self _

end TauCeti.Examples.StochasticGradientDescent
