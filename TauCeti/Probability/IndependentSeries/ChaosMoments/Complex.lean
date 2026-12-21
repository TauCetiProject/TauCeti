/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IndependentSeries.ChaosMoments
public import TauCeti.Probability.RandomSums.MomentBound.Complex
import TauCeti.Probability.RandomSums.Realization

/-!
# Moment convergence of phase and circular Gaussian series

For deterministic coefficients in a complex normed space, series with independent uniform
phases or standard circular Gaussians converge to a specified limit in one positive finite
moment exactly when they converge to it in every such moment. The limit belongs to every
corresponding `Lᵖ` space. This includes exponents below one and incomplete target spaces.

Uniform finite-sum moment multipliers control interval sums. The general moment-transfer
criterion then passes these estimates to the tails of the series. No measurability or
integrability assumption on the specified limit is needed in advance.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorems 6.4.2–6.4.4, pp. 34–37.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open TauCeti.Probability (partialSum)
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : Measure Ω} {ν : Measure ℂ} {a : ℕ → Ω → ℂ} {S : Ω → E} {p q : ℝ}

/-- A series with independent uniform phases or standard circular Gaussians that converges
in one positive finite moment converges in every positive finite moment, and its specified
limit has all these moments. The target need not be complete. -/
theorem memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ)
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw)
    (x : ℕ → E) (hp : 0 < p) (hq : 0 < q)
    (h : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) (.ofReal p) μ) atTop (𝓝 0)) :
    MemLp S (.ofReal q) μ ∧ Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) (.ofReal q) μ) atTop (𝓝 0) := by
  classical
  have := hi.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (ha 0).isProbabilityMeasure_iff.1 inferInstance
  have hm : MemLp (id : ℂ → ℂ) (.ofReal q) ν := by
    rcases hν with hν | hν
    · exact hν.memLp_id _
    · exact hν.memLp_id ENNReal.ofReal_ne_top
  have hZ (i : ℕ) : MemLp (fun ω ↦ a i ω • x i) (.ofReal q) μ := by
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using
      (ContinuousLinearMap.toSpanSingleton ℂ (x i)).comp_memLp' ((ha i).memLp hm)
  have hbound := TauCeti.momentBound_of_isUnitLaw_or_isStandardGaussianLaw (E := E) hν
    (q := q) hp
  apply TauCeti.Probability.memLp_and_tendsto_eLpNorm_partialSum_sub_of_finsetSum_le_mul
    hZ (ENNReal.ofReal_pos.mpr hp).ne' (ENNReal.ofReal_pos.mpr hq).ne'
    (4 * TauCeti.kahaneConst 1 q * TauCeti.kahaneConst p 1) (fun s ↦ ?_) h
  have he (r : ℝ≥0∞) : eLpNorm (fun ω ↦ ∑ i ∈ s, a i ω • x i) r μ =
      ν.lawNorm r (fun i : s ↦ x i) := by
    simpa only [← Finset.sum_coe_sort s, Finset.restrict_def] using
      (hi.restrict s).eLpNorm_sum_smul_eq_lawNorm (fun i ↦ ha i) r (fun i : s ↦ x i)
  rw [he, he, Measure.lawNorm_def, Measure.lawNorm_def]
  exact hbound.eLpNorm_sum_smul_le (fun i : s ↦ x i)

/-- For a series with independent uniform phases or standard circular Gaussians,
convergence to a specified vector in any two positive finite moments is equivalent. -/
theorem tendsto_eLpNorm_partialSum_sub_iff_of_isUnitLaw_or_isStandardGaussianLaw
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ)
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw)
    (x : ℕ → E) (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) (.ofReal p) μ) atTop (𝓝 0) ↔
    Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) (.ofReal q) μ) atTop (𝓝 0) :=
  ⟨fun h ↦ (hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw
      ha hν x hp hq h).2,
    fun h ↦ (hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw
      ha hν x hq hp h).2⟩

end ProbabilityTheory.iIndepFun
