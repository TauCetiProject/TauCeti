/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Weak limits of probability measures carried by converging sets

## Main results

* `MeasureTheory.ProbabilityMeasure.measure_closure_eq_one_of_eventually_subset_cthickening`:
  if probability measures `μ i` converge weakly to `ν`, eventually give full mass to sets `K i`,
  and every closed thickening of `L` eventually contains `K i`, then `ν` gives full mass to the
  closure of `L`.
* `MeasureTheory.ProbabilityMeasure.measure_closure_eq_one_of_tendsto_hausdorffEDist`: the same
  conclusion when the sets `K i` converge to `L` in the Hausdorff extended distance.

No compactness and no measurability of the sets is needed, and no full-support assumption on the
measures. The closure cannot be dropped: the Dirac masses at `1 / (n + 1)` all give full mass to
`(0, 1]` and converge weakly to the Dirac mass at `0`, which gives it mass `0`.

Ported from `BGW/MetricMeasure/CompactSupportLimit.lean` of random-trees-lean v1.0.1
(`probabilityMeasure_compact_limit_eq_one`), which states the sequence case for
`TopologicalSpace.NonemptyCompacts` in a Borel metric space.
-/

public section

open Filter Set Topology Metric
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

/-- If probability measures `μ i` converge weakly to `ν`, eventually give full mass to sets
`K i`, and every closed thickening of `L` eventually contains `K i`, then `ν` gives full mass to
the closure of `L`. -/
theorem measure_closure_eq_one_of_eventually_subset_cthickening {Ω ι : Type*}
    [PseudoEMetricSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {l : Filter ι} [l.NeBot]
    {μ : ι → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω} {K : ι → Set Ω} {L : Set Ω}
    (hμ : Tendsto μ l (𝓝 ν)) (hK : ∀ ε > 0, ∀ᶠ i in l, K i ⊆ cthickening ε L)
    (hμK : ∀ᶠ i in l, (μ i : Measure Ω) (K i) = 1) :
    (ν : Measure Ω) (closure L) = 1 := by
  have hneigh (ε : ℝ) (hε : 0 < ε) : (ν : Measure Ω) (cthickening ε L) = 1 := by
    have hevent : (fun i ↦ (μ i : Measure Ω) (cthickening ε L))
        =ᶠ[l] fun _ ↦ (1 : ℝ≥0∞) := by
      filter_upwards [hμK, hK ε hε] with i hiμ hiK
      apply le_antisymm prob_le_one
      rw [← hiμ]
      exact measure_mono hiK
    have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ
      (F := cthickening ε L) isClosed_cthickening
    rw [limsup_congr hevent, limsup_const] at hlimsup
    exact le_antisymm prob_le_one hlimsup
  have hfinite : ∃ R > 0, (ν : Measure Ω) (cthickening R L) ≠ ∞ := by
    refine ⟨1, zero_lt_one, ?_⟩
    rw [hneigh 1 zero_lt_one]
    exact ENNReal.one_ne_top
  have hlim := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
    (tendsto_measure_cthickening (μ := (ν : Measure Ω)) hfinite)
  have hconst : Tendsto (fun ε : ℝ ↦ (ν : Measure Ω) (cthickening ε L)) (𝓝[>] 0) (𝓝 1) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hneigh ε hε).symm
  exact tendsto_nhds_unique hlim hconst

/-- If probability measures `μ i` converge weakly to `ν`, eventually give full mass to sets
`K i`, and these sets converge to `L` in the Hausdorff extended distance, then `ν` gives full mass
to the closure of `L`. -/
theorem measure_closure_eq_one_of_tendsto_hausdorffEDist {Ω ι : Type*} [PseudoEMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {l : Filter ι} [l.NeBot]
    {μ : ι → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω} {K : ι → Set Ω} {L : Set Ω}
    (hμ : Tendsto μ l (𝓝 ν)) (hK : Tendsto (fun i ↦ hausdorffEDist (K i) L) l (𝓝 0))
    (hμK : ∀ᶠ i in l, (μ i : Measure Ω) (K i) = 1) :
    (ν : Measure Ω) (closure L) = 1 := by
  apply measure_closure_eq_one_of_eventually_subset_cthickening hμ _ hμK
  intro ε hε
  filter_upwards [hK.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))] with i hiK
  exact TauCeti.subset_cthickening_of_hausdorffEDist_le hiK.le

end MeasureTheory.ProbabilityMeasure
