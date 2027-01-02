/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Topology.ShrinkingCompactNhds
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-!
# Averages of vector-valued functions at a point of continuity

The Bochner averages of a function with values in a Banach space over sets shrinking to a point
where it is continuous converge to its value there. This is the counterpart for the Bochner
integral of `ContinuousAt.tendsto_setLAverage`, which treats extended nonnegative functions.

## Main results

* `ContinuousAt.tendsto_setAverage`: convergence of the averages over arbitrary sets of positive
  measure shrinking to the point.
* `ContinuousAt.tendsto_setAverage_shrinkingCompactNhds`: convergence of the averages over
  shrinking compact neighborhoods.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : X → E} {x : X}

/-- At a point `x` of continuity, the averages of a function with values in a Banach space over sets
shrinking to `x` tend to its value, for a measure that is finite on some neighborhood of `x` and
eventually positive on these sets. The function is assumed almost everywhere strongly measurable on
some neighborhood of `x`; the sets need be neither measurable nor neighborhoods of `x`. -/
theorem ContinuousAt.tendsto_setAverage {ι : Type*} {ν : Measure X} {l : Filter ι} {s : ι → Set X}
    (hf : ContinuousAt f x) (hfm : StronglyMeasurableAtFilter f (𝓝 x) ν)
    (hν : ν.FiniteAtFilter (𝓝 x)) (hs : Tendsto s l (𝓝 x).smallSets)
    (h0 : ∀ᶠ i in l, ν (s i) ≠ 0) :
    Tendsto (fun i ↦ ⨍ y in s i, f y ∂ν) l (𝓝 (f x)) := by
  have hpos : ∀ᶠ i in l, ν.real (s i) ≠ 0 := by
    filter_upwards [h0, hs.eventually hν.eventually] with i hi hfin
    exact ENNReal.toReal_ne_zero.2 ⟨hi, hfin.ne⟩
  rw [← tendsto_sub_nhds_zero_iff]
  refine ((hf.tendsto.mono_left inf_le_left).integral_sub_linear_isLittleO_ae hfm hν
    hs).tendsto_inv_smul_nhds_zero.congr' ?_
  filter_upwards [hpos] with i hi
  rw [setAverage_eq, smul_sub, inv_smul_smul₀ hi]

/-- At a point `x` of continuity, the averages of a function with values in a Banach space over
compact neighborhoods of `x` shrinking to `x`, of arbitrary shape, tend to its value. The function
is assumed almost everywhere strongly measurable on some neighborhood of `x`. -/
theorem ContinuousAt.tendsto_setAverage_shrinkingCompactNhds (hf : ContinuousAt f x)
    {m : Measure X} [m.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts m]
    (hfm : StronglyMeasurableAtFilter f (𝓝 x) m) :
    Tendsto (fun s ↦ ⨍ y in s, f y ∂m) (TauCeti.shrinkingCompactNhds x) (𝓝 (f x)) := by
  by_cases hx : ∃ K, IsCompact K ∧ K ∈ 𝓝 x
  · obtain ⟨K, hK, hKx⟩ := hx
    exact hf.tendsto_setAverage hfm ⟨K, hKx, hK.measure_lt_top⟩
      (tendsto_smallSets_iff.2 fun U hU ↦
        TauCeti.eventually_shrinkingCompactNhds.2 ⟨U, hU, fun _ hs _ _ ↦ hs⟩)
      (TauCeti.eventually_shrinkingCompactNhds.2
        ⟨univ, univ_mem, fun _ _ _ hn ↦ (m.measure_pos_of_mem_nhds hn).ne'⟩)
  · -- Without compact neighborhoods of `x` the filter is trivial.
    exact fun _ _ ↦ TauCeti.eventually_shrinkingCompactNhds.2
      ⟨univ, univ_mem, fun s _ hs hn ↦ (hx ⟨s, hs, hn⟩).elim⟩
