/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# Weak convergence to a measure carried by a separable set

On a separable pseudometric space whose open sets are measurable, the Lévy–Prokhorov distance
metrizes weak convergence of probability measures. The space itself need not be separable: if the
limit `ν` is carried by a separable set, then `μ i` converges weakly to `ν` if and only if the
Lévy–Prokhorov edistance of `μ i` and `ν` tends to `0`. The measures `μ i` are arbitrary probability
measures on the space.

This applies to the image of a measure on a separable space under a continuous map into any
pseudometric space whose open sets are measurable.

## Main results

* `TopologicalSpace.IsSeparable.tendsto_iff_tendsto_levyProkhorovEDist`: weak convergence to a
  measure carried by a separable set is convergence in Lévy–Prokhorov distance.
* `Continuous.tendsto_map_iff_tendsto_levyProkhorovEDist`: the case of the image of a measure on a
  separable space under a continuous map.
* `MeasureTheory.Measure.levyProkhorovEDist_le_two_mul_of_forall_biUnion_eball`: a bound of the
  Lévy–Prokhorov distance by comparing the two measures on unions of balls of one radius.

The proof is that of Mathlib's `MeasureTheory.LevyProkhorov.continuous_ofMeasure_probabilityMeasure`
for separable spaces, with finitely many balls in place of a measurable partition.
-/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace TauCeti

/-- Let the balls of radius `δ` about points `x j`, for `j ∈ t`, carry all but a mass `δ` of the
probability measure `μ`. If the mass of the union of any of these balls under `μ` exceeds its mass
under `ν` by at most `δ`, then the Lévy–Prokhorov edistance of `μ` and `ν` is at most `2 * δ`. Open
sets need not be measurable. -/
theorem _root_.MeasureTheory.Measure.levyProkhorovEDist_le_two_mul_of_forall_biUnion_eball
    {Ω κ : Type*} [PseudoEMetricSpace Ω] [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {x : κ → Ω} {t : Set κ} {δ : ℝ≥0∞}
    (ht : μ (⋃ j ∈ t, eball (x j) δ)ᶜ ≤ δ)
    (h : ∀ J ⊆ t, μ (⋃ j ∈ J, eball (x j) δ) ≤ ν (⋃ j ∈ J, eball (x j) δ) + δ) :
    levyProkhorovEDist μ ν ≤ 2 * δ := by
  have key {ε : ℝ≥0∞} (hε : 2 * δ < ε) (hεtop : ε < ∞) (B : Set Ω) :
      μ B ≤ ν (thickening ε.toReal B) + ε := by
    rw [two_mul] at hε
    -- Cover `B` by the balls it meets and the small set outside all the balls.
    let J : Set κ := {j ∈ t | (B ∩ eball (x j) δ).Nonempty}
    have hBJ : B ⊆ (⋃ j ∈ J, eball (x j) δ) ∪ (⋃ j ∈ t, eball (x j) δ)ᶜ := fun y hy ↦ by
      by_cases hyt : y ∈ ⋃ j ∈ t, eball (x j) δ
      · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hyt
        exact .inl (mem_iUnion₂.2 ⟨j, ⟨hj, y, hy, hyj⟩, hyj⟩)
      · exact .inr hyt
    have hJB : ⋃ j ∈ J, eball (x j) δ ⊆ thickening ε.toReal B := fun y hy ↦ by
      obtain ⟨j, ⟨-, z, hz, hzj⟩, hyj⟩ := mem_iUnion₂.1 hy
      rw [mem_thickening_iff_exists_edist_lt, ENNReal.ofReal_toReal hεtop.ne]
      exact ⟨z, hz, (edist_triangle_right y z (x j)).trans_lt
        ((ENNReal.add_lt_add hyj hzj).trans hε)⟩
    calc μ B ≤ μ (⋃ j ∈ J, eball (x j) δ) + μ (⋃ j ∈ t, eball (x j) δ)ᶜ :=
          (measure_mono hBJ).trans (measure_union_le _ _)
      _ ≤ ν (⋃ j ∈ J, eball (x j) δ) + δ + δ := add_le_add (h J (sep_subset _ _)) ht
      _ ≤ ν (thickening ε.toReal B) + ε := by
          rw [add_assoc]
          gcongr
  refine levyProkhorovEDist_le_of_forall μ ν _ fun ε B hε hεtop hB ↦ ⟨key hε hεtop B, ?_⟩
  -- The other inequality is the first one for the complement of the thickening of `B`.
  refine (ENNReal.add_le_add_iff_right (measure_ne_top ν Bᶜ)).1 ?_
  calc ν B + ν Bᶜ = μ univ := by rw [measure_add_measure_compl hB, measure_univ, measure_univ]
    _ ≤ μ (thickening ε.toReal B) + μ (thickening ε.toReal B)ᶜ := by
        rw [← union_compl_self (thickening ε.toReal B)]
        exact measure_union_le _ _
    _ ≤ μ (thickening ε.toReal B) + (ν Bᶜ + ε) := by
        gcongr
        exact (key hε hεtop _).trans
          (by gcongr; exact thickening_compl_thickening_self_subset_compl _ _)
    _ = μ (thickening ε.toReal B) + ε + ν Bᶜ := by rw [add_comm (ν Bᶜ), add_assoc]

/-- **Weak convergence to a measure carried by a separable set is Lévy–Prokhorov convergence.** On
any pseudometric space whose open sets are measurable, separable or not, if the probability measure
`ν` gives full mass to a separable set, then probability measures `μ i` converge weakly to `ν`
exactly when their Lévy–Prokhorov edistances to `ν` tend to `0`. -/
theorem _root_.TopologicalSpace.IsSeparable.tendsto_iff_tendsto_levyProkhorovEDist {Ω ι : Type*}
    [PseudoMetricSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {l : Filter ι}
    {μ : ι → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω} {s : Set Ω}
    (hs : TopologicalSpace.IsSeparable s) (hν : ∀ᵐ x ∂(ν : Measure Ω), x ∈ s) :
    Tendsto μ l (𝓝 ν) ↔
      Tendsto (fun i ↦ levyProkhorovEDist (μ i : Measure Ω) ν) l (𝓝 0) := by
  refine ⟨fun h ↦ ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_, .of_tendsto_levyProkhorovEDist⟩
  have hδ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- Finitely many balls of radius `ε / 2` carry all but a mass `ε / 2` of `ν`.
  obtain ⟨c, hc, hsc⟩ := hs
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (ν : Measure Ω)
  obtain ⟨u, hu⟩ := (hc.insert x₀).exists_eq_range (insert_nonempty _ _)
  have hνu : ∀ᵐ x ∂(ν : Measure Ω), x ∈ closure (range u) :=
    hν.mono fun x hx ↦ hu ▸ closure_mono (subset_insert x₀ c) (hsc hx)
  obtain ⟨N, hN⟩ := ((Measure.tendsto_measure_compl_biUnion_lt_eball _ hνu hδ).eventually
    (ge_mem_nhds hδ)).exists
  -- Eventually `μ i` gives each union of these balls at least its mass under `ν`, up to `ε / 2`.
  filter_upwards [(eventually_all_finite (finite_Iio N).powerset).2 fun J _ ↦
    h (ν.toMeasure_add_pos_gt_mem_nhds (G := ⋃ k ∈ J, eball (u k) (ε / 2))
      (isOpen_biUnion fun _ _ ↦ isOpen_eball) hδ)] with i hi
  rw [levyProkhorovEDist_comm]
  exact (Measure.levyProkhorovEDist_le_two_mul_of_forall_biUnion_eball _ _ hN fun J hJ ↦
    (hi J hJ).le).trans_eq (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top)

/-- **Weak convergence to the image of a measure on a separable space is Lévy–Prokhorov
convergence.** Let `ψ` be a continuous map from a separable space, with a probability measure `ν`,
to a pseudometric space whose open sets are measurable, separable or not. Then probability measures
`μ i` converge weakly to the image `ν.map ψ` exactly when their Lévy–Prokhorov edistances to it tend
to `0`. If `ψ` is not a.e.-measurable, then `ν.map ψ` is a point mass by convention, and the
statement still holds. -/
theorem _root_.Continuous.tendsto_map_iff_tendsto_levyProkhorovEDist {ι Y Ω : Type*} {l : Filter ι}
    [TopologicalSpace Y] [TopologicalSpace.SeparableSpace Y] [MeasurableSpace Y]
    [PseudoMetricSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {μ : ι → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Y} {ψ : Y → Ω} (hψ : Continuous ψ) :
    Tendsto μ l (𝓝 (ν.map ψ)) ↔
      Tendsto (fun i ↦ levyProkhorovEDist (μ i : Measure Ω) ((ν : Measure Y).map ψ)) l (𝓝 0) := by
  obtain ⟨s, hs, hν⟩ : ∃ s : Set Ω, TopologicalSpace.IsSeparable s ∧
      ∀ᵐ x ∂(ν.map ψ : Measure Ω), x ∈ s := by
    rw [ProbabilityMeasure.toMeasure_map]
    by_cases hψm : AEMeasurable ψ (ν : Measure Y)
    · exact ⟨closure (range ψ), (TopologicalSpace.isSeparable_range hψ).closure,
        (ae_map_iff hψm isClosed_closure.measurableSet).2
          (.of_forall fun y ↦ subset_closure (mem_range_self y))⟩
    · have := Measure.nonempty_of_not_aemeasurable hψm
      rw [Measure.map_of_not_aemeasurable_of_ne_zero hψm (IsProbabilityMeasure.ne_zero _)]
      exact ⟨closure {Classical.ofNonempty}, (countable_singleton _).isSeparable.closure,
        (ae_dirac_iff isClosed_closure.measurableSet).2 (subset_closure rfl)⟩
  rw [hs.tendsto_iff_tendsto_levyProkhorovEDist hν, ProbabilityMeasure.toMeasure_map]

end TauCeti
