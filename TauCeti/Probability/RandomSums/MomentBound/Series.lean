/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.RandomSums.Realization
public import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.IndependentSeries.ExtendedMoment

/-!
# Moment multipliers of convergent random series

A single independent sequence of scalar random variables of common law suffices
to test every moment multiplier for that law. The admissible constants for series
converging in probability are exactly the constants for finite sums. In particular,
a sharp finite Gaussian comparison extends with the same sharp constant to series,
including at exponents below one.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, Corollary 3.
-/

public section

open MeasureTheory Filter
open TauCeti.Probability (partialSum partialSum_apply)
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [MeasurableSpace 𝕜]
  [BorelSpace 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {μ : Measure Ω} {ν : Measure 𝕜} {a : ℕ → Ω → 𝕜} {p q : ℝ≥0∞} {K : ℝ≥0}

/-- **Series test for moment multipliers.** On any fixed independent realization of
a scalar law, a multiplier is admissible for finite sums if and only if it bounds
the same two moments of every limit in probability of a series with those scalars.
The target can be incomplete, and both exponents can be arbitrary. -/
theorem momentBound_iff_forall_tendstoInMeasure_partialSum (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) :
    TauCeti.MomentBound ν E q p K ↔
      ∀ (x : ℕ → E) (S : Ω → E),
        TendstoInMeasure μ (partialSum (fun i ω ↦ a i ω • x i)) atTop S →
          eLpNorm S q μ ≤ K * eLpNorm S p μ := by
  constructor
  · intro hb x S hc
    borelize E
    let X (i : ℕ) (ω : Ω) := a i ω • x i
    have hiX : iIndepFun X μ := hi.comp (fun i z ↦ z • x i)
      fun i ↦ (continuous_id.smul continuous_const).measurable
    have hX (i : ℕ) : AEStronglyMeasurable (X i) μ :=
      (ha i).aemeasurable.aestronglyMeasurable.smul_const (x i)
    have ht := hiX.tendsto_eLpNorm_partialSum_of_tendstoInMeasure hX hc
    refine le_of_tendsto_of_tendsto (ht q)
      (ENNReal.Tendsto.const_mul (ht p) (.inr ENNReal.coe_ne_top)) (.of_forall fun n ↦ ?_)
    have he : partialSum X n = fun ω ↦ ∑ i ∈ Finset.range n, a i ω • x i :=
      funext (partialSum_apply X n)
    simp only [he]
    exact hi.eLpNorm_finsetSum_smul_le_of_momentBound ha hb x (Finset.range n)
  · intro h
    refine TauCeti.momentBound_iff.2 fun n x ↦ ?_
    let y (i : ℕ) := if hi : i < n then x ⟨i, hi⟩ else 0
    let S (ω : Ω) := ∑ i : Fin n, a i ω • x i
    have hc : TendstoInMeasure μ (partialSum (fun i ω ↦ a i ω • y i)) atTop S := by
      refine (tendstoInMeasure_const S).congr' ?_ .rfl
      filter_upwards [eventually_ge_atTop n] with m hm
      refine .of_forall fun ω ↦ ?_
      rw [partialSum_apply, ← Finset.sum_subset (Finset.range_mono hm)
        (fun i _ hi ↦ by simp [y, mt Finset.mem_range.mpr hi]),
        ← Fin.sum_univ_eq_sum_range (fun i ↦ a i ω • y i)]
      simp [S, y]
    have he (r : ℝ≥0∞) : eLpNorm S r μ = ν.lawNorm r x :=
      (hi.precomp Fin.val_injective).eLpNorm_sum_smul_eq_lawNorm (fun i ↦ ha i) r x
    simpa only [he, Measure.lawNorm_def] using h y S hc

end ProbabilityTheory.iIndepFun
