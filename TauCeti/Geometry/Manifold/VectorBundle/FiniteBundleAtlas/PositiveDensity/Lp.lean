/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.PositiveDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Geometry.Manifold.Measure.Chart.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# `Lᵖ` norms for positive density measures read in a finite bundle atlas

Let `M` be a manifold without boundary modelled on a finite-dimensional real normed space `E` with
an additive Haar measure `μ`, let `ν` be a positive continuous density measure on `M`
(`TauCeti.IsPositiveDensityMeasure`), such as a Riemannian volume, and let `A` be a finite bundle
atlas of a fibre bundle over `M`. For every exponent `1 ≤ p ≤ ∞` the `Lᵖ` norm of a function on `M`
for `ν` is equivalent to the sum of the `Lᵖ` norms of its chart readings over the chart images for
`μ`, because on the domain of a chart of `A` the measure `ν` read in the chart and `μ` on the chart
image are bounded by constant multiples of each other
(`TauCeti.FiniteBundleAtlas.exists_map_restrict_dom_le_smul_and_restrict_image_le_smul`).

## Main results

* `TauCeti.FiniteBundleAtlas.exists_eLpNorm_le_mul_sum_eLpNorm`: the `Lᵖ` norm for `ν` is bounded by
  the `Lᵖ` norms of the chart readings.
* `TauCeti.FiniteBundleAtlas.exists_eLpNorm_comp_chart_symm_le_mul_eLpNorm`: conversely, the `Lᵖ`
  norms of the chart readings are bounded by the `Lᵖ` norm for `ν`.
-/

public section

open Bundle MeasureTheory Set
open scoped ENNReal NNReal Manifold

namespace TauCeti.FiniteBundleAtlas

section Topological

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MeasurableSpace M] [BorelSpace M]
  {F : Type*} [TopologicalSpace F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  {A : FiniteBundleAtlas E M F V} {ν : Measure M}
  {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]

/-- On the domain of chart `i`, a function on `M` and its chart reading have the same `Lᵖ` norms,
for `ν` and for the reading of `ν` in the chart. -/
private theorem eLpNorm_restrict_dom_eq (g : M → ε) (p : ℝ≥0∞) (i : Fin A.n) :
    eLpNorm g p (ν.restrict (A.dom i)) =
      eLpNorm (fun y ↦ g ((A.chart i).symm y)) p ((ν.restrict (A.dom i)).map (A.chart i)) := by
  have hdom : MeasurableSet (A.dom i) := (A.isOpen_dom i).measurableSet
  have he : AEMeasurable (A.chart i) (ν.restrict (A.dom i)) :=
    ((A.chart i).continuousOn.mono (A.dom_subset_chart_source i)).aemeasurable hdom
  have hae : (fun x ↦ g ((A.chart i).symm (A.chart i x))) =ᵐ[ν.restrict (A.dom i)] g := by
    filter_upwards [ae_restrict_mem hdom] with x hx
    rw [(A.chart i).left_inv (A.dom_subset_chart_source i hx)]
  by_cases hm : AEStronglyMeasurable (fun y ↦ g ((A.chart i).symm y))
      ((ν.restrict (A.dom i)).map (A.chart i))
  · rw [eLpNorm_map_measure hm he]
    exact (eLpNorm_congr_ae hae).symm
  · rw [eLpNorm_of_not_aestronglyMeasurable hm, eLpNorm_of_not_aestronglyMeasurable fun hg ↦ hm ?_]
    have hsource : (ν.restrict (A.dom i)).restrict (A.chart i).source = ν.restrict (A.dom i) := by
      rw [Measure.restrict_restrict (A.chart i).open_source.measurableSet,
        inter_eq_right.2 (A.dom_subset_chart_source i)]
    have h := (A.chart i).aestronglyMeasurable_comp_symm_map_iff
      (μ := ν.restrict (A.dom i)) (F := g)
    rw [hsource] at h
    exact h.2 hg

end Topological

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [MeasurableSpace M] [BorelSpace M]
  {F : Type*} [TopologicalSpace F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  {A : FiniteBundleAtlas E M F V} {ν : Measure M}

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]

/-- **The `Lᵖ` norm is bounded by the chart readings.** For `1 ≤ p ≤ ∞` there is a constant `C` such
that the `Lᵖ` norm for `ν` of every function on `M` is at most `C` times the sum over the charts of
`A` of the `Lᵖ` norms of its chart readings over the chart images. -/
theorem exists_eLpNorm_le_mul_sum_eLpNorm [TopologicalSpace.PseudoMetrizableSpace ε]
    (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν) (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ g : M → ε, eLpNorm g p ν ≤
      C * ∑ i, eLpNorm (fun y ↦ g ((A.chart i).symm y)) p (μ.restrict (A.image i)) := by
  choose C hC using fun i ↦
    exists_map_restrict_dom_le_smul_and_restrict_image_le_smul (A := A) hν μ i
  refine ⟨∑ i, C i ^ (1 / p).toReal, fun g ↦ ?_⟩
  calc eLpNorm g p ν = eLpNorm g p (ν.restrict univ) := by rw [Measure.restrict_univ]
    _ ≤ ∑ i, eLpNorm g p (ν.restrict (A.dom i)) :=
        eLpNorm_restrict_le_sum_of_subset_iUnion g hp A.iUnion_dom.ge
    _ ≤ ∑ i, (C i ^ (1 / p).toReal : ℝ≥0) *
          eLpNorm (fun y ↦ g ((A.chart i).symm y)) p (μ.restrict (A.image i)) := by
        gcongr with i
        rw [eLpNorm_restrict_dom_eq, ENNReal.coe_rpow_of_nonneg _ ENNReal.toReal_nonneg]
        exact eLpNorm_le_of_measure_le_smul (hC i).1
    _ ≤ _ := by
        rw [Finset.mul_sum]
        gcongr with i
        exact Finset.single_le_sum (f := fun i ↦ C i ^ (1 / p).toReal) (fun _ _ ↦ bot_le)
          (Finset.mem_univ i)

/-- **The chart readings are bounded by the `Lᵖ` norm.** For every exponent `p` there is a constant
`C` such that the `Lᵖ` norm of the reading of a function on `M` in any chart of `A`, over the chart
image, is at most `C` times its `Lᵖ` norm for `ν`. -/
theorem exists_eLpNorm_comp_chart_symm_le_mul_eLpNorm (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν)
    (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ (g : M → ε) (i : Fin A.n),
      eLpNorm (fun y ↦ g ((A.chart i).symm y)) p (μ.restrict (A.image i)) ≤ C * eLpNorm g p ν := by
  choose C hC using fun i ↦
    exists_map_restrict_dom_le_smul_and_restrict_image_le_smul (A := A) hν μ i
  refine ⟨∑ i, C i ^ (1 / p).toReal, fun g i ↦ ?_⟩
  calc eLpNorm (fun y ↦ g ((A.chart i).symm y)) p (μ.restrict (A.image i))
      ≤ (C i ^ (1 / p).toReal : ℝ≥0) * eLpNorm g p (ν.restrict (A.dom i)) := by
        rw [eLpNorm_restrict_dom_eq, ENNReal.coe_rpow_of_nonneg _ ENNReal.toReal_nonneg]
        exact eLpNorm_le_of_measure_le_smul (hC i).2
    _ ≤ _ := by
        gcongr
        · exact Finset.single_le_sum (f := fun i ↦ C i ^ (1 / p).toReal) (fun _ _ ↦ bot_le)
            (Finset.mem_univ i)
        · exact Measure.restrict_le_self

end TauCeti.FiniteBundleAtlas
