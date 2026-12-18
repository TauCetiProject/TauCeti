/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.MeasureTheory.Function.AlmostCompactRange
public import TauCeti.Probability.IndependentSeries.LevyEquivalence
public import TauCeti.Probability.IndependentSeries.TightConvergence

/-!
# The Itô–Nisio theorem for independent symmetric series

For independent sign-symmetric random vectors, the partial sums converge to a specified
random vector almost surely in norm if and only if they converge in probability in norm.
Each condition is also equivalent to convergence after applying every continuous real
linear functional, either almost surely or in probability. The exceptional set for a
scalar test may depend on the functional.

The summands and the specified limit are a.e. strongly measurable. No moment assumption,
completeness or separability of the normed target is required. The same results apply to
complex normed spaces through restriction of scalars to the reals.

Passing to the completion makes the limit law tight. The reflected-limit identity then
provides uniform tightness of the partial sums, so scalar convergence determines norm
convergence in probability. Lévy's equivalence theorem upgrades it to almost sure convergence.

## References

* K. Itô and M. Nisio, *On the convergence of sums of independent Banach space valued
  random variables*, Osaka J. Math. **5** (1968), 35–48, Theorems 3.1 and 4.1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.4.5.
-/

public section

open MeasureTheory Filter
open TauCeti.Probability (partialSum partialSum_apply aestronglyMeasurable_partialSum)
open scoped Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} {Z : ℕ → Ω → E} {S : Ω → E}

/-- **Itô–Nisio, convergence in probability.** Independent symmetric partial sums converge
in probability to a specified a.e. strongly measurable vector exactly when every continuous
real linear functional converges in probability to its evaluation at that vector.
The target normed space need not be complete. -/
theorem tendstoInMeasure_partialSum_iff_dual
    (hi : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ)
    (hS : AEStronglyMeasurable S μ) :
    TendstoInMeasure μ (partialSum Z) atTop S ↔
      ∀ L : StrongDual ℝ E,
        TendstoInMeasure μ (fun n ω ↦ L (partialSum Z n ω)) atTop (L ∘ S) := by
  refine ⟨fun h L ↦ h.uniformContinuous_comp L.uniformContinuous, fun hc ↦ ?_⟩
  have := hi.isProbabilityMeasure
  -- Tightness is available in the completion even if the original target is incomplete.
  let J := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := E)
  borelize (UniformSpace.Completion E)
  have hJS : AEStronglyMeasurable (J ∘ S) μ :=
    J.continuous.comp_aestronglyMeasurable hS
  have ht : IsTightMeasureSet {μ.map (J ∘ S)} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, hεK⟩ := hJS.exists_isCompact_measure_preimage_compl_le μ hε
    refine ⟨K, hK, ?_⟩
    simp only [Set.mem_singleton_iff, forall_eq]
    rw [Measure.map_apply_of_aemeasurable hJS.aemeasurable hK.isClosed.measurableSet.compl]
    exact hεK.le
  have hiJ : iIndepFun (fun i ↦ J ∘ Z i) μ :=
    hi.comp (fun _ ↦ J) (fun _ ↦ J.continuous.measurable)
  have hcJ (L : StrongDual ℝ (UniformSpace.Completion E)) :
      TendstoInMeasure μ (fun n ω ↦ L (partialSum (fun i ↦ J ∘ Z i) n ω))
        atTop (L ∘ J ∘ S) := by
    simpa only [partialSum_apply, Function.comp_def, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, map_sum] using
      hc (L.comp J.toContinuousLinearMap)
  have hJ := hiJ.tendstoInMeasure_partialSum_of_dual_of_isTightMeasureSet
    (fun i ↦ J.continuous.comp_aestronglyMeasurable (hZ i))
    (fun i ↦ by simpa only [Function.comp_def, map_neg] using
      (hs i).comp J.continuous.measurable) hJS ht hcJ
  -- The embedding preserves every distance appearing in the convergence criterion.
  simpa only [tendstoInMeasure_iff_dist, partialSum_apply, Function.comp_apply,
    ← map_sum, J.isometry.dist_eq] using hJ

/-- **Itô–Nisio, almost sure convergence versus scalar convergence in probability.**
The scalar exceptional sets and rates may depend on the continuous linear functional. -/
theorem ae_tendsto_partialSum_iff_dual_tendstoInMeasure
    (hi : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ)
    (hS : AEStronglyMeasurable S μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ partialSum Z n ω) atTop (𝓝 (S ω))) ↔
      ∀ L : StrongDual ℝ E,
        TendstoInMeasure μ (fun n ω ↦ L (partialSum Z n ω)) atTop (L ∘ S) := by
  have := hi.isProbabilityMeasure
  rw [← hi.tendstoInMeasure_partialSum_iff_dual hZ hs hS]
  exact ⟨tendstoInMeasure_of_tendsto_ae
    (fun n ↦ aestronglyMeasurable_partialSum (fun i _ ↦ hZ i)),
    hi.ae_tendsto_partialSum_of_tendstoInMeasure_of_aestronglyMeasurable hZ⟩

/-- **Itô–Nisio, almost sure scalar tests.** Almost sure norm convergence of independent
symmetric partial sums to one specified random vector is equivalent to almost sure
convergence to its evaluation separately for each continuous real linear functional. -/
theorem ae_tendsto_partialSum_iff_dual_ae_tendsto
    (hi : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ)
    (hS : AEStronglyMeasurable S μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ partialSum Z n ω) atTop (𝓝 (S ω))) ↔
      ∀ L : StrongDual ℝ E,
        ∀ᵐ ω ∂μ, Tendsto (fun n ↦ L (partialSum Z n ω)) atTop (𝓝 (L (S ω))) := by
  have := hi.isProbabilityMeasure
  constructor
  · intro h L
    exact h.mono fun ω hω ↦ (L.continuous.tendsto _).comp hω
  · intro h
    apply (hi.ae_tendsto_partialSum_iff_dual_tendstoInMeasure hZ hs hS).2
    intro L
    exact tendstoInMeasure_of_tendsto_ae
      (fun n ↦ L.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_partialSum (fun i _ ↦ hZ i))) (h L)

end ProbabilityTheory.iIndepFun
