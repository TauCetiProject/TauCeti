/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.MeasureTheory.Integral.CurveIntegral.ArcLength
import TauCeti.Analysis.ConstantSpeed
import TauCeti.Topology.ConnectedComponents

/-!
# Line integrals and the trace of a path

The arc-length measure of a continuous path `γ` of finite length on `[0, 1]` counts every passage
of `γ`, while the one-dimensional Hausdorff measure `μH[1]` sees only its trace `γ '' [0, 1]`. So
the first dominates the second: `μH[1] (γ '' S) ≤ ds(S)` for every `S ⊆ [0, 1]`, and the line
integral `∫_γ ρ ds` of a Borel density `ρ` is at least the integral of `ρ` over the trace against
`μH[1]`.

Applying this to a real function `u` that does not increase distances gives a lower bound for line
integrals that only sees the values of `u` along the path: a path on which `u` takes the values `a`
and `b` satisfies `∫_γ g(u) ds ≥ ∫_a^b g` for every Borel `g : ℝ → [0, ∞]`. With `u` a coordinate or
the distance to a point, this is how a density depending on `u` alone is shown to be admissible for
a path family.

## Main statements

* `TauCeti.eVariationOn_le_arcLengthMeasure`: the variation of a path on an interval is at most the
  arc-length measure of the interval.
* `TauCeti.hausdorffMeasure_image_le_arcLengthMeasure`: `μH[1] (γ '' S) ≤ ds(S)`.
* `TauCeti.setLIntegral_hausdorffMeasure_image_le_lineIntegral`: the integral of a density over the
  trace of a path against `μH[1]` is at most its line integral.
* `TauCeti.setLIntegral_uIcc_le_lineIntegral_comp`: if `u` is `1`-Lipschitz, then `∫_γ g(u) ds` is
  at least the integral of `g` between any two values of `u` along `γ`.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, Chapter I, Section D.
* H. Federer, *Geometric Measure Theory*, Section 2.10.13.
-/

open Set MeasureTheory
open scoped ENNReal

public section

namespace TauCeti

/-- The variation of a continuous path of finite length on an interval contained in `[0, 1]`, open
or closed at either end, is at most the arc-length measure of that interval. -/
theorem eVariationOn_le_arcLengthMeasure {E : Type*} [PseudoEMetricSpace E] {γ : ℝ → E} {I : Set ℝ}
    (h : arcLength γ 0 1 ≠ ∞) (hγ : ContinuousOn γ (Icc 0 1)) (hI : I.OrdConnected)
    (hI01 : I ⊆ Icc 0 1) : eVariationOn γ I ≤ arcLengthMeasure γ I := by
  refine iSup_le fun p => ?_
  obtain ⟨n, u, hu, huI⟩ := p
  calc ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))
      ≤ eVariationOn γ (Icc (u 0) (u n)) :=
        eVariationOn.sum_le_of_monotoneOn_Iic (hu.monotoneOn _) fun i hi =>
          ⟨hu (Nat.zero_le i), hu hi⟩
    _ = arcLengthMeasure γ (Ioc (u 0) (u n)) :=
        (arcLengthMeasure_Ioc h hγ (hI01 (huI 0)).1 (hI01 (huI n)).2).symm
    _ ≤ arcLengthMeasure γ I :=
        measure_mono (Ioc_subset_Icc_self.trans (hI.out (huI 0) (huI n)))

section Hausdorff

variable {E : Type*} [EMetricSpace E] [MeasurableSpace E] [BorelSpace E] {γ : ℝ → E}

/-- The one-dimensional Hausdorff measure of the image of a set `S ⊆ [0, 1]` of parameters under a
continuous path of finite length is at most the arc-length measure of `S`. No measurability of `S`
is required. -/
theorem hausdorffMeasure_image_le_arcLengthMeasure {S : Set ℝ} (h : arcLength γ 0 1 ≠ ∞)
    (hγ : ContinuousOn γ (Icc 0 1)) (hS : S ⊆ Icc 0 1) :
    μH[1] (γ '' S) ≤ arcLengthMeasure γ S := by
  -- It suffices to bound the measure of the image by that of every open set `U` containing `S`.
  rw [S.measure_eq_iInf_isOpen (arcLengthMeasure γ)]
  refine le_iInf₂ fun U hSU => le_iInf fun hU => ?_
  -- Such a set has countably many components, which are disjoint intervals.
  have : Countable (ConnectedComponents U) := hU.countable_connectedComponents
  have hsub : γ '' S ⊆ ⋃ c : ConnectedComponents U, γ '' (c.carrierIn ∩ Icc 0 1) := by
    rw [← image_iUnion, ← iUnion_inter, ConnectedComponents.iUnion_carrierIn]
    exact image_mono (subset_inter hSU hS)
  calc μH[1] (γ '' S) ≤ ∑' c : ConnectedComponents U, μH[1] (γ '' (c.carrierIn ∩ Icc 0 1)) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' c : ConnectedComponents U, arcLengthMeasure γ c.carrierIn :=
        tsum_le_tsum fun c =>
          (eVariationOn.hausdorffMeasure_image_le γ _).trans <|
            (eVariationOn_le_arcLengthMeasure h hγ
              (c.isPreconnected_carrierIn.ordConnected.inter ordConnected_Icc)
              inter_subset_right).trans (measure_mono inter_subset_left)
    _ = arcLengthMeasure γ U := by
        rw [← measure_iUnion ConnectedComponents.pairwise_disjoint_carrierIn
          fun c => (hU.isOpen_carrierIn c).measurableSet, ConnectedComponents.iUnion_carrierIn]

/-- The line integral of a Borel density along a continuous path is at least the integral of the
density over the trace of the path against the one-dimensional Hausdorff measure. -/
theorem setLIntegral_hausdorffMeasure_image_le_lineIntegral {ρ : E → ℝ≥0∞}
    (hγ : ContinuousOn γ (Icc 0 1)) (hρ : Measurable ρ) :
    ∫⁻ x in γ '' Icc 0 1, ρ x ∂μH[1] ≤ lineIntegral γ ρ := by
  by_cases h : arcLength γ 0 1 = ∞
  · simp [h]
  have hγm : AEMeasurable γ ((arcLengthMeasure γ).restrict (Icc 0 1)) :=
    hγ.aemeasurable measurableSet_Icc
  rw [lineIntegral_of_arcLength_ne_top h, ← lintegral_map' hρ.aemeasurable hγm]
  refine lintegral_mono' (Measure.le_iff.2 fun B hB => ?_) le_rfl
  rw [Measure.map_apply_of_aemeasurable hγm hB, Measure.restrict_apply hB,
    Measure.restrict_apply' measurableSet_Icc, ← image_preimage_inter]
  exact hausdorffMeasure_image_le_arcLengthMeasure h hγ inter_subset_right

end Hausdorff

/-- If `u` is a real function that does not increase distances and `g : ℝ → [0, ∞]` is Borel, then
the line integral of `g ∘ u` along a continuous path is at least the integral of `g` between any two
values that `u` takes along the path. -/
theorem setLIntegral_uIcc_le_lineIntegral_comp {E : Type*} [EMetricSpace E] {γ : ℝ → E} {u : E → ℝ}
    {g : ℝ → ℝ≥0∞} {s t : ℝ} (hu : LipschitzWith 1 u) (hg : Measurable g)
    (hγ : ContinuousOn γ (Icc 0 1)) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫⁻ x in uIcc (u (γ s)) (u (γ t)), g x ≤ lineIntegral γ (fun z => g (u z)) := by
  borelize E
  have hst : uIcc s t ⊆ Icc 0 1 := uIcc_subset_Icc hs ht
  have hsub : uIcc (u (γ s)) (u (γ t)) ⊆ u '' (γ '' Icc 0 1) := by
    rw [← image_comp]
    exact (intermediate_value_uIcc ((hu.continuous.comp_continuousOn hγ).mono hst)).trans
      (image_mono hst)
  refine le_trans ?_ (setLIntegral_hausdorffMeasure_image_le_lineIntegral hγ
    (hg.comp hu.continuous.measurable))
  -- The map `u` carries `μH[1]` on the trace to a measure dominating Lebesgue measure on the image.
  rw [← lintegral_map hg hu.continuous.measurable]
  refine lintegral_mono' (Measure.le_iff.2 fun B hB => ?_) le_rfl
  rw [Measure.map_apply hu.continuous.measurable hB, Measure.restrict_apply hB,
    Measure.restrict_apply (hu.continuous.measurable hB), ← hausdorffMeasure_real]
  calc μH[1] (B ∩ uIcc (u (γ s)) (u (γ t))) ≤ μH[1] (u '' (u ⁻¹' B ∩ γ '' Icc 0 1)) := by
        rw [image_preimage_inter]
        exact measure_mono (inter_subset_inter_right B hsub)
    _ ≤ μH[1] (u ⁻¹' B ∩ γ '' Icc 0 1) := by
        simpa using hu.hausdorffMeasure_image_le zero_le_one _

end TauCeti
