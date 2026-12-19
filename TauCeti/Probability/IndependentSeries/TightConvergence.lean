/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.MeasureTheory.Measure.Tight.Dual
public import TauCeti.MeasureTheory.Measure.Tight.Reflection
public import TauCeti.Probability.IndependentSeries.Reflection
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.MeasureTheory.Function.AlmostCompactRange

/-!
# Scalar convergence of symmetric series

For independent sign-symmetric summands, convergence in probability against each continuous
real linear functional implies convergence in probability in norm to a specified random
a.e. strongly measurable vector. The scalar exceptional sets and rates may depend on the
functional.

The normed target need not be complete or separable. Passing to the completion gives tightness
of the specified limit law. The reflected-limit identity
`ProbabilityTheory.iIndepFun.reflected_limit_law` supplies uniform tightness of the errors,
and `MeasureTheory.IsTightMeasureSet.tendstoInMeasure_iff_dual` upgrades the scalar tests.
This gives the convergence-in-measure step in the Itô–Nisio theorem.

## References

* K. Itô and M. Nisio, *On the convergence of sums of independent Banach space valued
  random variables*, Osaka J. Math. **5** (1968), 35–48, Theorem 4.1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.4.5.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open TauCeti.Probability (partialSum partialSum_apply aestronglyMeasurable_partialSum)
open scoped Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} {Z : ℕ → Ω → E} {S : Ω → E}

/-- Scalar convergence in probability of independent symmetric partial sums to the evaluations
of one vector with tight law implies convergence in probability in norm to that vector. -/
private theorem tendstoInMeasure_partialSum_of_dual_of_isTightMeasureSet
    (hi : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ)
    (hS : AEStronglyMeasurable S μ) (ht : IsTightMeasureSet {μ.map S})
    (hc : ∀ L : StrongDual ℝ E,
      TendstoInMeasure μ (fun n ω ↦ L (partialSum Z n ω)) atTop (L ∘ S)) :
    TendstoInMeasure μ (partialSum Z) atTop S := by
  have herror (n : ℕ) : AEStronglyMeasurable (fun ω ↦ partialSum Z n ω - S ω) μ :=
    (aestronglyMeasurable_partialSum (fun i _ ↦ hZ i)).sub hS
  exact (ht.range_map_sub_of_reflected_law (fun n ↦ (herror n).aemeasurable)
    (hi.reflected_limit_law hZ hs hS hc)).tendstoInMeasure_iff_dual ℝ
      (fun n ↦ (herror n).aemeasurable) |>.2 hc

/-- Scalar convergence in probability of independent symmetric partial sums to the evaluations
of one a.e. strongly measurable vector implies convergence in probability in norm to that vector.
The target normed space need not be complete or separable. -/
theorem tendstoInMeasure_partialSum_of_dual
    (hi : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ)
    (hS : AEStronglyMeasurable S μ)
    (hc : ∀ L : StrongDual ℝ E,
      TendstoInMeasure μ (fun n ω ↦ L (partialSum Z n ω)) atTop (L ∘ S)) :
    TendstoInMeasure μ (partialSum Z) atTop S := by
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

end ProbabilityTheory.iIndepFun
