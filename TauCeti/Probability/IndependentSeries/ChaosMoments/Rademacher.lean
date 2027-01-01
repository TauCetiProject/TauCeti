/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.IndependentSeries.ChaosMoments
import TauCeti.MeasureTheory.Function.LpSeminorm.BoundedFamily
import TauCeti.Probability.IndependentSeries.LevyEquivalence
import TauCeti.Probability.IndependentSeries.MomentConvergence
import TauCeti.Probability.RandomSums.MomentBound.Rademacher

/-!
# From convergence in probability to moment convergence for sign series

For a series with independent real signs and fixed vector coefficients, convergence in
probability to a given limit implies convergence to it in every positive finite moment.
In particular, one can recover second moments of scalar tests without assuming any
integrability of their limits. The ambient normed space need not be complete or separable.

Lévy's equivalence theorem gives almost sure boundedness of the partial sums. A uniform
fourth-to-second moment comparison bounds their second moments. The moment version of
Itô–Nisio gives convergence in mean square, and Kahane's inequalities give all other moments.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.4, Theorems 6.4.2–6.4.5.
-/

public section

open MeasureTheory Filter
open TauCeti.Probability (partialSum partialSum_apply memLp_partialSum rademacherMeasure)
open scoped ENNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {ε : ℕ → Ω → ℝ} {x : ℕ → E} {S : Ω → E}

/-- **Moment convergence of a Rademacher series.** If the partial sums converge in
probability to `S`, then `S` belongs to every finite `Lᵖ` and the partial sums converge
to it in each of these spaces, including for exponents below one. -/
theorem memLp_and_tendsto_eLpNorm_partialSum_sub_of_tendstoInMeasure_rademacher
    (hi : iIndepFun ε μ) (hε : ∀ i, HasLaw (ε i) rademacherMeasure μ)
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ ε i ω • x i) atTop S)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) :
    MemLp S p μ ∧ Tendsto
      (fun n ↦ eLpNorm (partialSum (fun i ω ↦ ε i ω • x i) n - S) p μ) atTop (𝓝 0) := by
  have := hi.isProbabilityMeasure
  borelize E
  let X (i : ℕ) (ω : Ω) := ε i ω • x i
  have hind : iIndepFun X μ := hi.comp (fun i z ↦ z • x i) fun i ↦ by fun_prop
  have hm (i : ℕ) : MemLp (X i) 2 μ :=
    (ContinuousLinearMap.toSpanSingleton ℝ (x i)).comp_memLp' ((hε i).memLp_rademacherMeasure 2)
  have hae := hind.ae_tendsto_partialSum_of_tendstoInMeasure_of_aestronglyMeasurable
    (fun i ↦ (hm i).aestronglyMeasurable) hc
  have hK (n : ℕ) : eLpNorm (partialSum X n) 4 μ ≤
      TauCeti.kahaneConst 2 4 * eLpNorm (partialSum X n) 2 μ := by
    rw [funext (partialSum_apply X n)]
    simpa only [ENNReal.ofReal_ofNat, X] using
      hi.eLpNorm_finsetSum_smul_le_of_momentBound hε
        (TauCeti.momentBound_rademacherMeasure zero_lt_two (by norm_num : (0 : ℝ) < 4))
        x (Finset.range n)
  have hbd : (⨆ n, eLpNorm (partialSum X n) 2 μ) < ∞ := by
    refine iSup_eLpNorm_lt_top_of_eLpNorm_le_mul_of_ae_bounded (by norm_num)
      (fun n ↦ memLp_partialSum fun i _ ↦ hm i) hK ?_
    filter_upwards [hae] with ω hω
    obtain ⟨M, hM⟩ := hω.norm.bddAbove_range
    exact ⟨M, fun n ↦ hM (Set.mem_range_self n)⟩
  have hneg (i : ℕ) : IdentDistrib (fun ω ↦ -X i ω) (X i) μ μ := by
    have hs : IdentDistrib (fun ω ↦ -ε i ω) (ε i) μ μ :=
      ((Measure.measurePreserving_neg rademacherMeasure).fun_comp_hasLaw (hε i)).identDistrib (hε i)
    simpa only [Function.comp_def, neg_smul, X] using
      hs.comp (show Measurable fun z : ℝ ↦ z • x i by fun_prop)
  have h₂ := (hind.memLp_and_tendsto_eLpNorm_partialSum_sub_of_bounded
    (fun i ↦ (hm i).aestronglyMeasurable) hneg hc zero_lt_two ENNReal.ofNat_ne_top hbd).2
  simpa only [ENNReal.ofReal_toReal hp'] using
    hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_hasLaw_rademacherMeasure
      (S := S) hε x zero_lt_two
      (ENNReal.toReal_pos hp hp') (by simpa only [ENNReal.ofReal_ofNat, Pi.sub_def] using h₂)

end ProbabilityTheory.iIndepFun
