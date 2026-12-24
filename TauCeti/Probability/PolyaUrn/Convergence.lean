/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Convergence
public import TauCeti.Probability.PolyaUrn.Predictive
import TauCeti.MeasureTheory.Function.UniformIntegrable

/-!
# Pólya urns: convergence of the proportions and the proportion as a conditional expectation

For the draw sequence `X` of a Pólya urn with positive initial weights `a`, the proportion
`urnProportion a X c n = (a c + #{i < n | X i = c}) / (∑ j, a j + n)` of a colour `c` is a
martingale for the filtration of past draws, with values in `[0, 1]`. A bounded martingale is
uniformly integrable, so the martingale convergence theorems apply: the proportion converges almost
surely, and after `n` draws it is the conditional expectation of its almost sure limit given those
draws. In Bayesian terms, `(a c + k_c) / (∑ j, a j + n)` is the posterior mean of the limiting
proportion of colour `c` after observing counts `k` in `n` draws. Taking `n = 0`, the mean of the
limit is the initial share `a c / ∑ j, a j`.

## Main results

* `TauCeti.Probability.exists_abs_urnProportion_le`: the proportions of a colour are bounded
  uniformly in the number of draws, for any real weights.
* `TauCeti.Probability.uniformIntegrable_urnProportion`: for almost everywhere measurable draws
  under a finite measure, the proportions of a colour are uniformly integrable.
* `TauCeti.Probability.IsPolyaUrn.ae_tendsto_urnProportion_limitProcess`: the proportion of each
  colour of a Pólya urn converges almost surely.
* `TauCeti.Probability.IsPolyaUrn.urnProportion_ae_eq_condExp`: if the proportions of colour `c`
  converge almost surely to `θ`, then the proportion after `n` draws is `E[θ | X 0, …, X (n - 1)]`
  almost surely.
* `TauCeti.Probability.IsPolyaUrn.integral_eq_of_tendsto_urnProportion`: the almost sure limit
  of the proportions of colour `c` has mean `a c / ∑ j, a j`.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press,
  2019, §4.3.2 (almost sure convergence of the proportion) and §4.6 (uniformly integrable
  martingales).
* R. Pemantle, *A survey of random processes with reinforcement*, Probability Surveys 4 (2007),
  §2.1, Theorem 2.1, and §4.2.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace TauCeti.Probability

/-- The proportions of a colour are bounded uniformly in the number of draws and the outcome,
whatever the signs of the weights. -/
theorem exists_abs_urnProportion_le {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    (X : ℕ → Ω → ι) (c : ι) : ∃ B : ℝ, ∀ n ω, |urnProportion a X c n ω| ≤ B := by
  -- The bound `(|a c| + n) / |∑ j, a j + n|` of `abs_urnProportion_le` tends to `1`.
  have hlim : Tendsto (fun n : ℕ => (|a c| + n) / |∑ j, a j + n|) atTop (𝓝 1) := by
    have h := tendsto_add_mul_div_add_mul_atTop_nhds |a c| (∑ j, a j) 1 one_ne_zero
    simp only [one_mul, div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈-∑ j, a j⌉₊] with n hn
    rw [abs_of_nonneg (a := ∑ j, a j + (n : ℝ)) (by linarith [Nat.ceil_le.1 hn])]
  obtain ⟨B, hB⟩ := hlim.bddAbove_range
  exact ⟨B, fun n ω => (abs_urnProportion_le a X c n ω).trans (hB ⟨n, rfl⟩)⟩

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ι} {a : ι → ℝ}

/-- For almost everywhere measurable draws under a finite measure, the proportions
`urnProportion a X c n`, `n : ℕ`, of a colour `c` are uniformly integrable: they are bounded
uniformly in `n`. -/
theorem uniformIntegrable_urnProportion [IsFiniteMeasure μ] (a : ι → ℝ) (c : ι)
    (hX : ∀ i, AEMeasurable (X i) μ) : UniformIntegrable (urnProportion a X c) 1 μ := by
  obtain ⟨B, hB⟩ := exists_abs_urnProportion_le a X c
  refine (memLp_const B).uniformIntegrable_of_eNorm_le le_rfl ENNReal.one_ne_top
    (fun n => (integrable_urnProportion a c n fun i => hX i).aestronglyMeasurable)
    fun n => ae_of_all _ fun ω => ?_
  rw [eNorm_le_iff_norm_le, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hB n ω).trans (le_abs_self B)

/-- **The proportions of a Pólya urn converge almost surely.** For each colour `c`, the proportion
`urnProportion a X c n` converges almost surely, as `n → ∞`, to the limit process of the
martingale `urnProportion a X c` for the filtration of past draws. -/
theorem IsPolyaUrn.ae_tendsto_urnProportion_limitProcess (h : IsPolyaUrn μ X a) (c : ι) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => urnProportion a X c n ω) atTop
      (𝓝 ((drawFiltration X h.measurable).limitProcess (urnProportion a X c) μ ω)) := by
  have := h.isProbabilityMeasure
  exact (h.martingale_urnProportion c).submartingale.ae_tendsto_limitProcess_of_uniformIntegrable
    (uniformIntegrable_urnProportion a c fun i => (h.measurable i).aemeasurable)

/-- **The proportion of a Pólya urn is the conditional expectation of its limit.** If the
proportions of colour `c` converge almost surely to `θ`, then for every `n` the proportion
`urnProportion a X c n = (a c + #{i < n | X i = c}) / (∑ j, a j + n)` is almost surely the
conditional expectation of `θ` given the first `n` draws. No measurability of `θ` is assumed. -/
theorem IsPolyaUrn.urnProportion_ae_eq_condExp (h : IsPolyaUrn μ X a) (c : ι) {θ : Ω → ℝ}
    (hθ : ∀ᵐ ω ∂μ, Tendsto (fun n => urnProportion a X c n ω) atTop (𝓝 (θ ω))) (n : ℕ) :
    urnProportion a X c n =ᵐ[μ] μ[θ | drawFiltration X h.measurable n] := by
  have := h.isProbabilityMeasure
  have hUI := uniformIntegrable_urnProportion (μ := μ) a c
    fun i => (h.measurable i).aemeasurable
  -- The limit process of the martingale is `θ` almost surely, by uniqueness of limits.
  have hlim : (drawFiltration X h.measurable).limitProcess (urnProportion a X c) μ =ᵐ[μ] θ := by
    filter_upwards [h.ae_tendsto_urnProportion_limitProcess c, hθ] with ω h₁ h₂
    exact tendsto_nhds_unique h₁ h₂
  exact ((h.martingale_urnProportion c).ae_eq_condExp_limitProcess hUI n).trans
    (condExp_congr_ae hlim)

/-- **The mean of the limit proportion.** If the proportions of colour `c` of a Pólya urn converge
almost surely to `θ`, then `θ` has mean `a c / ∑ j, a j`, the initial share of colour `c`. -/
theorem IsPolyaUrn.integral_eq_of_tendsto_urnProportion (h : IsPolyaUrn μ X a) (c : ι)
    {θ : Ω → ℝ} (hθ : ∀ᵐ ω ∂μ, Tendsto (fun n => urnProportion a X c n ω) atTop (𝓝 (θ ω))) :
    ∫ ω, θ ω ∂μ = a c / ∑ j, a j := by
  have := h.isProbabilityMeasure
  rw [← integral_condExp ((drawFiltration X h.measurable).le 0),
    integral_congr_ae (h.urnProportion_ae_eq_condExp c hθ 0).symm]
  simp

end TauCeti.Probability
