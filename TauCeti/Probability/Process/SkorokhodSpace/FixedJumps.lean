/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import TauCeti.Probability.Process.SkorokhodSpace.Topology

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Probability.Process.SkorokhodSpace.Separable
import TauCeti.Topology.Order.Cadlag

/-!
# Fixed jump times of a law on càdlàg paths

A time `t` is a fixed jump time of a measure `P` on càdlàg paths if the paths that jump at `t` have
positive measure. A path has countably many jumps, but these may depend on the path, so a law can
have none at all: the law of `1_{[U, ∞)}`, with `U` uniform on `[0, 1]`, is an example. This file
shows that every s-finite measure on the paths has at most countably many fixed jump times. Outside
them, evaluation is almost everywhere continuous for the J1 topology
(`TauCeti.Cadlag.continuousAt_eval_iff`), so weak convergence of laws on path space passes to
finite-dimensional laws there.

The set of fixed jump times can be infinite, as for the point mass at `t ↦ ⌊t⌋`.

## Main declarations

* `TauCeti.Cadlag.countable_setOf_not_ae_continuousAt`: at all but countably many times, almost
  every path is continuous.
* `TauCeti.Cadlag.dense_setOf_ae_continuousAt`: the times at which almost every path is continuous
  are dense.
* `TauCeti.Cadlag.countable_setOf_measure_jumpSize_pos`: the first statement in terms of jump sizes.

## Implementation notes

Ethier and Kurtz bound, for each `ε` and `δ`, the number of times at which a jump of size `ε` has
probability `δ`. Here the statement is instead reduced to the countability of the discontinuities of
one càdlàg path: for a probability measure `P`, the joint law under `P` of `x` and `x t` is a càdlàg
function of `t`, with values in the metrizable space of probability measures, whose left limit at
`t` is the joint law of `x` and the left limit of `x` at `t`. At its continuity times these two
joint laws agree, which forces almost every `x` to be continuous there.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, Lemma 7.7, p. 131.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §13, p. 138,
  and §16, p. 174.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace TauCeti.Cadlag

variable {E : Type*} [PseudoEMetricSpace E] [SecondCountableTopology E]

/-- For a law `P` of càdlàg paths there is a càdlàg curve in a metrizable space whose continuity
times are times at which `P`-almost every path is continuous: the joint law of a path and its value
at time `t`, as a function of `t`. -/
private theorem exists_cadlag_forall_ae_continuousAt [MeasurableSpace E] [BorelSpace E]
    (P : Measure (Cadlag E)) [IsProbabilityMeasure P] :
    ∃ F : Cadlag (ProbabilityMeasure (Cadlag E × E)),
      ∀ t, ContinuousAt F t → ∀ᵐ x : Cadlag E ∂P, ContinuousAt x t := by
  have hval (t : ℝ≥0) : Measurable fun x : Cadlag E ↦ (x, x t) :=
    measurable_id.prodMk (measurable_eval t)
  have hleft (t : ℝ≥0) : Measurable fun x : Cadlag E ↦ (x, leftLim x t) :=
    measurable_id.prodMk (measurable_leftLim t)
  -- The law of the pair formed by the path and its value at `t` is a càdlàg function of `t`.
  have hlaw (t : ℝ≥0) : Tendsto (fun s ↦ (P.map fun x : Cadlag E ↦ (x, x s)).toProbabilityMeasure)
      (𝓝[<] t) (𝓝 (P.map fun x : Cadlag E ↦ (x, leftLim x t)).toProbabilityMeasure) :=
    (tendstoInDistribution_of_ae_tendsto (fun s ↦ (hval s).aemeasurable) (hleft t).aemeasurable
      (ae_of_all _ fun x ↦ tendsto_const_nhds.prodMk_nhds
        (x.isCadlag.tendsto_nhdsLT_leftLim t))).tendsto
  refine ⟨⟨fun s ↦ (P.map fun x : Cadlag E ↦ (x, x s)).toProbabilityMeasure, fun t ↦ ?_,
    fun t ↦ ⟨_, hlaw t⟩⟩, fun t ht ↦ ?_⟩
  · exact (tendstoInDistribution_of_ae_tendsto (fun s ↦ (hval s).aemeasurable)
      (hval t).aemeasurable (ae_of_all _ fun x ↦ tendsto_const_nhds.prodMk_nhds
        (x.isCadlag.isRightContinuous t))).tendsto
  -- At a continuity time, a path has the same joint law with its value as with its left limit.
  rcases eq_or_ne t 0 with rfl | ht0
  · exact ae_of_all _ fun x ↦
      ContinuousWithinAt.continuousAt_of_isBot (x.isCadlag.isRightContinuous 0) isBot_zero
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_of_ne_zero ht0⟩
  have heq : P.map (fun x : Cadlag E ↦ (x, leftLim x t)) = P.map fun x : Cadlag E ↦ (x, x t) := by
    simpa using congrArg ProbabilityMeasure.toMeasure
      (tendsto_nhds_unique (hlaw t) (ht.tendsto.mono_left nhdsWithin_le_nhds))
  have hset : MeasurableSet {p : Cadlag E × E | edist (leftLim p.1 t) p.2 = 0} :=
    (((measurable_leftLim t).comp measurable_fst).edist measurable_snd)
      (measurableSet_singleton 0)
  have hae : ∀ᵐ p ∂P.map fun x : Cadlag E ↦ (x, x t), edist (leftLim p.1 t) p.2 = 0 := by
    rw [← heq, ae_map_iff (hleft t).aemeasurable hset]
    exact ae_of_all _ fun x ↦ edist_self _
  filter_upwards [(ae_map_iff (hval t).aemeasurable hset).1 hae] with x hx
  refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, x.isCadlag.isRightContinuous t⟩
  rw [ContinuousWithinAt, ← (EMetric.inseparable_iff.2 hx).nhds_eq]
  exact x.isCadlag.tendsto_nhdsLT_leftLim t

/-- **Fixed jump times are countable.** For an s-finite measure on càdlàg paths, almost every path
is continuous at `t`, for all but countably many times `t`. -/
theorem countable_setOf_not_ae_continuousAt (P : Measure (Cadlag E)) [SFinite P] :
    {t | ¬∀ᵐ x : Cadlag E ∂P, ContinuousAt x t}.Countable := by
  borelize E
  rcases eq_zero_or_neZero P with rfl | _
  · simp
  obtain ⟨F, hF⟩ := exists_cadlag_forall_ae_continuousAt P.toFinite
  refine F.countable_setOf_not_continuousAt.mono fun t ht ↦ mt (hF t) ?_
  simpa only [ae_toFinite, mem_ofPred_eq] using ht

/-- For an s-finite measure on càdlàg paths, the times at which almost every path is continuous are
dense in the half-line. -/
theorem dense_setOf_ae_continuousAt (P : Measure (Cadlag E)) [SFinite P] :
    Dense {t | ∀ᵐ x : Cadlag E ∂P, ContinuousAt x t} := by
  borelize E
  rcases eq_zero_or_neZero P with rfl | _
  · simp
  obtain ⟨F, hF⟩ := exists_cadlag_forall_ae_continuousAt P.toFinite
  refine F.dense_setOf_continuousAt.mono fun t ht ↦ ?_
  simpa only [mem_ofPred_eq, ae_toFinite] using hF t ht

/-- For an s-finite measure on càdlàg paths, only countably many times carry a jump with positive
measure. -/
theorem countable_setOf_measure_jumpSize_pos {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] (P : Measure (Cadlag E)) [SFinite P] :
    {t | P {x | 0 < x.jumpSize t} ≠ 0}.Countable := by
  have h (x : Cadlag E) (t : ℝ≥0) : 0 < x.jumpSize t ↔ ¬ContinuousAt x t := by
    rw [← jumpSize_eq_zero_iff, (x.jumpSize_nonneg t).lt_iff_ne', ne_eq]
  simpa only [h, ae_iff] using countable_setOf_not_ae_continuousAt P

end TauCeti.Cadlag
