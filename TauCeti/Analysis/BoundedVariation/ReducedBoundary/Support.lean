/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.BoundedVariation.DeGiorgi
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.LowDimension

/-!
# Points of the reduced boundary lie in the support of `Hⁿ⁻¹ ⌊ ∂*s`

Let `Ω` be an open set of a real inner product space `E` of finite dimension `n` and `s` a set.
Every point `x` of the reduced boundary `∂*s` lies in the support of the measure `Hⁿ⁻¹ ⌊ ∂*s`
(`TauCeti.reducedBoundary_subset_support_restrict`): `x` lies in the support of the perimeter
measure `|Dχ_s|` (`TauCeti.variationMeasure_preimage_closedBall_ne_zero`), which is `Hⁿ⁻¹ ⌊ ∂*s` by
De Giorgi's theorem (`TauCeti.variationMeasure_eq_comap_restrict_reducedBoundary`, and
`TauCeti.variationMeasure_eq_comap_restrict_reducedBoundary_of_finrank_le_one` for `n ≤ 1`).

Consequently `∂*s` lies in the closure of any set `T` containing `Hⁿ⁻¹`-almost every point of
`∂*s` (`TauCeti.reducedBoundary_subset_closure_inter_of_ae`), so the closure of `∂*s` is the
closure of `∂*s ∩ T` (`TauCeti.closure_reducedBoundary_eq_closure_inter_of_ae`): the closure of
the reduced boundary does not see `Hⁿ⁻¹`-null subsets of it.
-/

public section

open MeasureTheory TopologicalSpace Set Metric Module

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {s T : Set E}

/-- **The reduced boundary lies in the support of its Hausdorff measure.** Every point of `∂*s` lies
in the support of `Hⁿ⁻¹ ⌊ ∂*s`. -/
theorem reducedBoundary_subset_support_restrict :
    reducedBoundary volume Ω s ⊆
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)).support := by
  intro x hx
  rw [Metric.nhds_basis_closedBall.mem_measureSupport]
  intro r hr
  have hvar : variationMeasure volume Ω (s.indicator 1) =
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)).comap ((↑) : Ω → E) := by
    rcases Nat.lt_or_ge 1 (finrank ℝ E) with hn | hn
    · exact variationMeasure_eq_comap_restrict_reducedBoundary hn
    · exact variationMeasure_eq_comap_restrict_reducedBoundary_of_finrank_le_one hn
  have hemb : MeasurableEmbedding ((↑) : Ω → E) :=
    MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet
  refine pos_iff_ne_zero.2 fun h0 => variationMeasure_preimage_closedBall_ne_zero hx hr ?_
  rw [hvar, hemb.comap_apply]
  exact measure_mono_null (image_preimage_subset _ _) h0

/-- The reduced boundary `∂*s` lies in the closure of `∂*s ∩ T` for every set `T` containing
`Hⁿ⁻¹`-almost every point of `∂*s`. -/
theorem reducedBoundary_subset_closure_inter_of_ae
    (hT : ∀ᵐ y ∂μHE[finrank ℝ E - 1], y ∈ reducedBoundary volume Ω s → y ∈ T) :
    reducedBoundary volume Ω s ⊆ closure (reducedBoundary volume Ω s ∩ T) := by
  intro x hx
  have hx' := reducedBoundary_subset_support_restrict hx
  have hae : reducedBoundary volume Ω s =ᵐ[μHE[finrank ℝ E - 1]]
      (reducedBoundary volume Ω s ∩ T : Set E) := by
    filter_upwards [hT] with y hy
    exact ⟨fun h => ⟨h, hy h⟩, fun h => h.1⟩
  rw [Measure.restrict_congr_set hae] at hx'
  exact (Measure.support_restrict_subset hx').1

/-- The closure of the reduced boundary `∂*s` is the closure of `∂*s ∩ T` for every set `T`
containing `Hⁿ⁻¹`-almost every point of `∂*s`. -/
theorem closure_reducedBoundary_eq_closure_inter_of_ae
    (hT : ∀ᵐ y ∂μHE[finrank ℝ E - 1], y ∈ reducedBoundary volume Ω s → y ∈ T) :
    closure (reducedBoundary volume Ω s) = closure (reducedBoundary volume Ω s ∩ T) :=
  (closure_minimal (reducedBoundary_subset_closure_inter_of_ae hT) isClosed_closure).antisymm
    (closure_mono inter_subset_left)

end TauCeti
