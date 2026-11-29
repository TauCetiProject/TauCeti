/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Integrability and measurability on sets

Let `G` be a topological space with a measurable structure in which open sets are measurable. A
function that agrees on an open set `U` of finite measure with `Φ ∘ π`, for a locally constant map
`π : U → R` to a finite type, is a simple function on `U` for the pulled-back measure, hence
integrable on `U` (`MeasureTheory.integrableOn_of_eq_comp`).

This file also records `ContinuousOn.aestronglyMeasurable_slice_inter_Ioi`, giving a.e. strong
measurability of the right-tail slices `K x` on `I ∩ Ioi x` for a kernel `K` continuous on
`{(x, v) | x ∈ I ∧ v ∈ I ∧ x ≤ v}`.
-/

public section

namespace MeasureTheory

variable {G R E : Type*} [MeasurableSpace G] {μ : Measure G} [NormedAddCommGroup E]
  [TopologicalSpace G] [OpensMeasurableSpace G]

/-- In a space whose open sets are measurable, a function that agrees on an open set `U` of finite
measure with a function of a locally constant map `π : U → R` to a finite type is integrable on
`U`. -/
theorem integrableOn_of_eq_comp [Finite R] {U : Set G} (hU : IsOpen U) (hμU : μ U ≠ ⊤)
    {π : U → R} (hπ : IsLocallyConstant π) {f : G → E} {Φ : R → E}
    (hf : ∀ x : U, f x = Φ (π x)) : IntegrableOn f U μ := by
  have : IsFiniteMeasure (μ.comap Subtype.val) :=
    ⟨by
      rw [comap_subtypeVal_apply hU.measurableSet, Set.image_univ, Subtype.range_coe]
      exact hμU.lt_top⟩
  -- `π` is a simple function on `U`: its fibres are open and its range is finite
  let p : SimpleFunc U R := ⟨π, fun r ↦ (hπ.isOpen_fiber r).measurableSet, Set.toFinite _⟩
  have hp : ⇑p = π := SimpleFunc.coe_mk _ _ _
  have hfp : f ∘ Subtype.val = p.map Φ := by
    rw [SimpleFunc.coe_map, hp]
    exact funext hf
  rw [integrableOn_iff_comap_subtypeVal hU.measurableSet, hfp]
  exact (p.map Φ).integrable_of_isFiniteMeasure

end MeasureTheory

section

open MeasureTheory Set Function

/-- A kernel `K` continuous on `{(x, v) | x ∈ I ∧ v ∈ I ∧ x ≤ v}` has almost everywhere strongly
measurable slice `K x` on `I ∩ Ioi x` for every `x ∈ I`. -/
theorem ContinuousOn.aestronglyMeasurable_slice_inter_Ioi
    {α γ : Type*} [TopologicalSpace α] [LinearOrder α] [ClosedIicTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace γ]
    [SecondCountableTopologyEither α γ] [TopologicalSpace.PseudoMetrizableSpace γ]
    {μ : Measure α} {I : Set α} {K : α → α → γ}
    (hK : ContinuousOn (uncurry K) {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≤ p.2})
    (hI : MeasurableSet I) {x : α} (hx : x ∈ I) :
    AEStronglyMeasurable (K x) (μ.restrict (I ∩ Ioi x)) :=
  (hK.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ (hv : _ ∈ I ∩ Ioi x) ↦ ⟨hx, hv.1, hv.2.le⟩).aestronglyMeasurable
    (hI.inter measurableSet_Ioi)

end
