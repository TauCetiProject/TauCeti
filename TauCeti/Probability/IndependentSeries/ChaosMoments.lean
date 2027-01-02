/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.MeasureTheory.Function.LpSeminorm.Moment.Transfer
public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Probability.RandomSums.Realization
import TauCeti.MeasureTheory.Function.LpSeminorm.BoundedFamily

/-!
# Moment convergence of random series

This file gives criteria for the partial sums of a random series in a normed space to converge in
a moment to a random vector `S`. The limit `S` is specified in advance; completeness and
separability of the space are unnecessary, and no measurability of `S` is assumed.

A comparison of two moments, uniform over the sums over intervals, transfers convergence from one
moment to the other: passing to the limit in the terminal index gives convergence of the remaining
tails. If the comparison goes from a smaller to a larger moment, convergence in measure suffices:
it already implies convergence in the smaller moment.

For independent coefficients `aᵢ` with a common law and deterministic vectors `xᵢ`, a moment
multiplier `TauCeti.MomentBound` of the law supplies the comparison for the series `∑ i, aᵢ xᵢ`.
The four equivalent modes of convergence for unit and standard Gaussian coefficient laws are in
`TauCeti.Probability.IndependentSeries.ChaosMoments.Equivalence`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorems 6.4.2–6.4.4, pp. 34–37.
-/

public section

open MeasureTheory Filter
open TauCeti.Probability (partialSum partialSum_apply aestronglyMeasurable_partialSum)
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {Z : ℕ → Ω → E} {S : Ω → E} {p q : ℝ≥0∞}

/-- A uniform comparison on sums over intervals transfers convergence of the partial sums
from one moment to another. No independence or completeness assumption is needed. -/
theorem tendsto_eLpNorm_partialSum_sub_of_finsetSum_le_mul
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (hp : p ≠ 0) (C : ℝ≥0)
    (hcomp : ∀ n m : ℕ, eLpNorm (fun ω ↦ ∑ i ∈ Finset.Ico n m, Z i ω) q μ ≤
      C * eLpNorm (fun ω ↦ ∑ i ∈ Finset.Ico n m, Z i ω) p μ)
    (h : Tendsto (fun n ↦ eLpNorm (partialSum Z n - S) p μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (partialSum Z n - S) q μ) atTop (𝓝 0) := by
  apply tendsto_eLpNorm_sub_of_increment_le_mul
    (fun n ↦ aestronglyMeasurable_partialSum (fun i _ ↦ hZ i)) hp C ?_ h
  intro n
  filter_upwards [eventually_ge_atTop n] with m hnm
  have heq : partialSum Z m - partialSum Z n = fun ω ↦ ∑ i ∈ Finset.Ico n m, Z i ω := by
    ext ω
    exact partialSum_sub_partialSum Z hnm ω
  simpa only [heq] using hcomp n m

/-- A uniform comparison on sums over intervals transfers convergence to a nonzero target
moment and gives moment membership of the limit if each summand has that moment. -/
theorem memLp_and_tendsto_eLpNorm_partialSum_sub_of_finsetSum_le_mul
    (hZ : ∀ i, MemLp (Z i) q μ) (hp : p ≠ 0) (hq : q ≠ 0) (C : ℝ≥0)
    (hcomp : ∀ n m : ℕ, eLpNorm (fun ω ↦ ∑ i ∈ Finset.Ico n m, Z i ω) q μ ≤
      C * eLpNorm (fun ω ↦ ∑ i ∈ Finset.Ico n m, Z i ω) p μ)
    (h : Tendsto (fun n ↦ eLpNorm (partialSum Z n - S) p μ) atTop (𝓝 0)) :
    MemLp S q μ ∧ Tendsto (fun n ↦ eLpNorm (partialSum Z n - S) q μ) atTop (𝓝 0) := by
  have ht := tendsto_eLpNorm_partialSum_sub_of_finsetSum_le_mul
    (fun i ↦ (hZ i).aestronglyMeasurable) hp C hcomp h
  exact ⟨memLp_of_tendsto_eLpNorm_sub hq
    (.of_forall fun n ↦ memLp_partialSum (fun i _ ↦ hZ i)) ht, ht⟩

/-- On a finite measure space, suppose the `Lᵖ` norms of the sums over intervals of a series in
`Lᵖ` control their `Lᵠ` norms uniformly for some `q > p > 0`. If the partial sums converge in
measure, then their limit belongs to `Lᵠ` and they converge to it in `Lᵠ`. Independence is not
needed. -/
theorem _root_.MeasureTheory.TendstoInMeasure.memLp_and_tendsto_eLpNorm_partialSum_sub
    [IsFiniteMeasure μ] (h : TendstoInMeasure μ (partialSum Z) atTop S)
    (hZ : ∀ i, MemLp (Z i) p μ) (hp : p ≠ 0) (hpq : p < q) (C : ℝ≥0)
    (hcomp : ∀ n m : ℕ, eLpNorm (fun ω ↦ ∑ i ∈ Finset.Ico n m, Z i ω) q μ ≤
      C * eLpNorm (fun ω ↦ ∑ i ∈ Finset.Ico n m, Z i ω) p μ) :
    MemLp S q μ ∧ Tendsto (fun n ↦ eLpNorm (partialSum Z n - S) q μ) atTop (𝓝 0) := by
  have hK (n : ℕ) : eLpNorm (partialSum Z n) q μ ≤ C * eLpNorm (partialSum Z n) p μ := by
    simpa only [funext (partialSum_apply Z n), Finset.range_eq_Ico] using hcomp 0 n
  obtain ⟨hS, ht⟩ := h.memLp_and_tendsto_eLpNorm_sub_of_eLpNorm_le_mul hpq
    (.of_forall fun n ↦ memLp_partialSum fun i _ ↦ hZ i) (.of_forall hK)
  exact ⟨hS, tendsto_eLpNorm_partialSum_sub_of_finsetSum_le_mul
    (fun i ↦ (hZ i).aestronglyMeasurable) hp C hcomp ht⟩

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [MeasurableSpace 𝕜]
  [BorelSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {μ : Measure Ω} {ν : Measure 𝕜} {a : ℕ → Ω → 𝕜} {S : Ω → E}
  {p q : ℝ≥0∞} {K : ℝ≥0}

/-- A uniform moment multiplier for a coefficient law transfers convergence of an independent
series to a nonzero target moment and gives moment membership of its specified random limit.
The coefficients must have the target moment; the normed target need not be complete. -/
theorem memLp_and_tendsto_eLpNorm_partialSum_sub_of_momentBound
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ)
    (hm : MemLp (id : 𝕜 → 𝕜) q ν) (hb : TauCeti.MomentBound ν E q p K)
    (x : ℕ → E) (hp : p ≠ 0) (hq : q ≠ 0)
    (h : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) p μ) atTop (𝓝 0)) :
    MemLp S q μ ∧ Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) q μ) atTop (𝓝 0) := by
  have hZ (i : ℕ) : MemLp (fun ω ↦ a i ω • x i) q μ := by
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using
      (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).comp_memLp' ((ha i).memLp hm)
  exact TauCeti.Probability.memLp_and_tendsto_eLpNorm_partialSum_sub_of_finsetSum_le_mul
    hZ hp hq K (fun n m ↦ hi.eLpNorm_finsetSum_smul_le_of_momentBound ha hb x (Finset.Ico n m)) h

/-- Suppose a coefficient law with a finite moment of order `p > 0` has a uniform multiplier to a
larger moment `q`. If an independent series with these coefficients converges in probability, then
its limit belongs to `Lᵠ` and the series converges to it in `Lᵠ`. No symmetry of the law and no
completeness of the normed target are assumed. -/
theorem memLp_and_tendsto_eLpNorm_partialSum_sub_of_momentBound_of_tendstoInMeasure
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ)
    (hm : MemLp (id : 𝕜 → 𝕜) p ν) (hb : TauCeti.MomentBound ν E q p K)
    (hp : p ≠ 0) (hpq : p < q) {x : ℕ → E}
    (h : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) :
    MemLp S q μ ∧ Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) q μ) atTop (𝓝 0) := by
  have := hi.isProbabilityMeasure
  refine h.memLp_and_tendsto_eLpNorm_partialSum_sub (fun i ↦ ?_) hp hpq K
    fun n m ↦ hi.eLpNorm_finsetSum_smul_le_of_momentBound ha hb x (Finset.Ico n m)
  simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using
    (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).comp_memLp' ((ha i).memLp hm)

end ProbabilityTheory.iIndepFun
