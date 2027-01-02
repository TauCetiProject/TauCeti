/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.CentralLimit
public import TauCeti.MeasureTheory.Function.LpSeminorm.Moment.Transfer
public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.RandomSums.Realization
import TauCeti.MeasureTheory.Function.LpSeminorm.BoundedFamily
import TauCeti.Probability.Distributions.Rademacher.Realization

/-!
# Moment convergence of sign and Gaussian series

For a series with deterministic vector coefficients and independent real signs or
standard real Gaussians, convergence in one positive finite moment implies convergence
in every positive finite moment, and the limit belongs to each corresponding `Lᵖ` space.
The limit is specified in advance; completeness and separability of the normed target
are unnecessary. Real scalars can also act on a complex normed space.

The finite Kahane comparisons control every interval sum. Passing to the limit in the
terminal index gives convergence of the remaining tails in every moment. A general
finite-subsum comparison criterion isolates this step for other coefficient laws.

For a coefficient law whose moment of some larger order is controlled by the given one,
convergence in probability already implies convergence in the larger moment. This follows from the
criterion `MeasureTheory.TendstoInMeasure.memLp_and_tendsto_eLpNorm_sub_of_eLpNorm_le_mul` for the
partial sums; `memLp_and_tendsto_eLpNorm_partialSum_sub_of_isStandardGaussianLaw` in
`GaussianExpSquare/Bound.lean` is the Gaussian case.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorems 6.4.2–6.4.4, pp. 34–37.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open TauCeti.Probability (partialSum partialSum_apply aestronglyMeasurable_partialSum
  memLp_partialSum)
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {Z : ℕ → Ω → E} {S : Ω → E} {p q : ℝ≥0∞}

/-- A uniform comparison on finite subsums transfers convergence of the partial sums
from one moment to another. No independence or completeness assumption is needed. -/
theorem tendsto_eLpNorm_partialSum_sub_of_finsetSum_le_mul
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (hp : p ≠ 0) (C : ℝ≥0)
    (hcomp : ∀ s : Finset ℕ, eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) q μ ≤
      C * eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) p μ)
    (h : Tendsto (fun n ↦ eLpNorm (partialSum Z n - S) p μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (partialSum Z n - S) q μ) atTop (𝓝 0) := by
  apply tendsto_eLpNorm_sub_of_increment_le_mul
    (fun n ↦ aestronglyMeasurable_partialSum (fun i _ ↦ hZ i)) hp C ?_ h
  intro n
  filter_upwards [eventually_ge_atTop n] with m hnm
  have heq : partialSum Z m - partialSum Z n = fun ω ↦ ∑ i ∈ Finset.Ico n m, Z i ω := by
    ext ω
    exact partialSum_sub_partialSum Z hnm ω
  simpa only [heq] using hcomp (Finset.Ico n m)

/-- A uniform comparison on finite subsums transfers convergence to a nonzero target
moment and gives moment membership of the limit if each summand has that moment. -/
theorem memLp_and_tendsto_eLpNorm_partialSum_sub_of_finsetSum_le_mul
    (hZ : ∀ i, MemLp (Z i) q μ) (hp : p ≠ 0) (hq : q ≠ 0) (C : ℝ≥0)
    (hcomp : ∀ s : Finset ℕ, eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) q μ ≤
      C * eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) p μ)
    (h : Tendsto (fun n ↦ eLpNorm (partialSum Z n - S) p μ) atTop (𝓝 0)) :
    MemLp S q μ ∧ Tendsto (fun n ↦ eLpNorm (partialSum Z n - S) q μ) atTop (𝓝 0) := by
  have ht := tendsto_eLpNorm_partialSum_sub_of_finsetSum_le_mul
    (fun i ↦ (hZ i).aestronglyMeasurable) hp C hcomp h
  exact ⟨memLp_of_tendsto_eLpNorm_sub hq
    (.of_forall fun n ↦ memLp_partialSum (fun i _ ↦ hZ i)) ht, ht⟩

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

section MomentBound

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
    hZ hp hq K (hi.eLpNorm_finsetSum_smul_le_of_momentBound ha hb x) h

/-- Suppose a coefficient law with a finite moment of order `p` has a uniform
multiplier from this moment to a larger one, of order `q`. If an independent series with these
coefficients converges in probability, then its specified limit belongs to `Lᵠ` and the series
converges to it in `Lᵠ`. The normed target need not be complete. -/
theorem memLp_and_tendsto_eLpNorm_partialSum_sub_of_momentBound_of_tendstoInMeasure
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ)
    (hm : MemLp (id : 𝕜 → 𝕜) p ν) (hb : TauCeti.MomentBound ν E q p K)
    (hpq : p < q) {x : ℕ → E}
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) :
    MemLp S q μ ∧ Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) q μ) atTop (𝓝 0) := by
  have := hi.isProbabilityMeasure
  have hq : q ≠ 0 := (bot_le.trans_lt hpq).ne'
  -- An intermediate exponent is nonzero, and the finite sums have a moment of order `q`.
  obtain ⟨r, hpr, hrq⟩ := exists_between hpq
  have hK (s : Finset ℕ) : eLpNorm (fun ω ↦ ∑ i ∈ s, a i ω • x i) q μ ≤
      K * eLpNorm (fun ω ↦ ∑ i ∈ s, a i ω • x i) r μ :=
    (hi.eLpNorm_finsetSum_smul_le_of_momentBound ha hb x s).trans
      (mul_le_mul' le_rfl (eLpNorm_le_eLpNorm_of_exponent_le hpr.le))
  have hZ (i : ℕ) : MemLp (fun ω ↦ a i ω • x i) q μ := by
    have h : MemLp (fun ω ↦ a i ω • x i) p μ := ((ha i).memLp hm).smul (memLp_top_const (x i))
    refine (memLp_iff_eLpNorm_of_ne_zero hq).2 (lt_of_le_of_lt ?_
      (ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := K)) h.eLpNorm_lt_top))
    simpa only [Finset.sum_singleton] using
      hi.eLpNorm_finsetSum_smul_le_of_momentBound ha hb x {i}
  have hS (n : ℕ) : eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n) q μ ≤
      K * eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n) r μ := by
    simpa only [funext (partialSum_apply (fun i ω ↦ a i ω • x i) n)] using hK (Finset.range n)
  exact TauCeti.Probability.memLp_and_tendsto_eLpNorm_partialSum_sub_of_finsetSum_le_mul
    hZ (bot_le.trans_lt hpr).ne' hq K hK (hc.memLp_and_tendsto_eLpNorm_sub_of_eLpNorm_le_mul hrq
      (.of_forall fun n ↦ (memLp_partialSum fun i _ ↦ hZ i).mono_exponent hrq.le)
      (.of_forall hS)).2

end MomentBound

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {a : ℕ → Ω → ℝ} {S : Ω → E} {p q : ℝ}

/-- A real-sign series converging in one positive finite moment converges in every
positive finite moment, with its specified limit in the corresponding `Lᵖ` space.
This includes quasi-norm exponents below one and incomplete target spaces. -/
theorem memLp_and_tendsto_eLpNorm_partialSum_sub_of_hasLaw_rademacherMeasure
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) TauCeti.Probability.rademacherMeasure μ)
    (x : ℕ → E) (hp : 0 < p) (hq : 0 < q)
    (h : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) (.ofReal p) μ) atTop (𝓝 0)) :
    MemLp S (.ofReal q) μ ∧ Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) (.ofReal q) μ) atTop (𝓝 0) := by
  classical
  have hZ (i : ℕ) : MemLp (fun ω ↦ a i ω • x i) (.ofReal q) μ := by
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using
      (ContinuousLinearMap.toSpanSingleton ℝ (x i)).comp_memLp'
        ((ha i).memLp_rademacherMeasure (.ofReal q))
  apply TauCeti.Probability.memLp_and_tendsto_eLpNorm_partialSum_sub_of_finsetSum_le_mul
    hZ (ENNReal.ofReal_pos.mpr hp).ne' (ENNReal.ofReal_pos.mpr hq).ne'
    (TauCeti.kahaneConst p q) (fun s ↦ ?_) h
  have he (r : ℝ) (hr : 0 < r) :
      eLpNorm (fun ω ↦ ∑ i ∈ s, a i ω • x i) (.ofReal r) μ =
        ENNReal.ofReal (TauCeti.rademacherMoment r (fun i : s ↦ x i)) := by
    simpa only [← Finset.sum_coe_sort s, Finset.restrict_def] using
      (hi.restrict s).eLpNorm_sum_smul_eq_ofReal_rademacherMoment
        (fun i ↦ ha i) hr (fun i ↦ x i)
  rw [he q hq, he p hp, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (TauCeti.rademacherMoment_le_kahaneConst_mul hp hq (fun i : s ↦ x i))

/-- A standard real Gaussian series converging in one positive finite moment converges
in every positive finite moment, and its limit has all those moments. The vector space
may be incomplete, and real coefficients may act on a complex normed space. -/
theorem memLp_and_tendsto_eLpNorm_partialSum_sub_of_hasLaw_gaussianReal
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) (gaussianReal 0 1) μ)
    (x : ℕ → E) (hp : 0 < p) (hq : 0 < q)
    (h : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) (.ofReal p) μ) atTop (𝓝 0)) :
    MemLp S (.ofReal q) μ ∧ Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) (.ofReal q) μ) atTop (𝓝 0) := by
  have hZ (i : ℕ) : MemLp (fun ω ↦ a i ω • x i) (.ofReal q) μ := by
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using
      (ContinuousLinearMap.toSpanSingleton ℝ (x i)).comp_memLp'
        ((ha i).memLp (memLp_id_gaussianReal' (.ofReal q) ENNReal.ofReal_ne_top))
  apply TauCeti.Probability.memLp_and_tendsto_eLpNorm_partialSum_sub_of_finsetSum_le_mul
    hZ (ENNReal.ofReal_pos.mpr hp).ne' (ENNReal.ofReal_pos.mpr hq).ne'
    (TauCeti.kahaneConst p q) (fun s ↦ ?_) h
  simpa only [← Finset.sum_coe_sort s, Finset.restrict_def] using
    (hi.restrict s).eLpNorm_sum_smul_gaussianReal_le_kahaneConst_mul
      (fun i ↦ ha i) hp (fun i ↦ x i)

end ProbabilityTheory.iIndepFun
