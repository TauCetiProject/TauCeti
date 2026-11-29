/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Dynamics.Ergodic.InvariantProbabilities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Invariant probabilities of continuous flows

A flow-invariant probability is preserved by every time map. The flow average of a probability
for a real flow is obtained by choosing a time uniformly in the unit interval and applying that
time map to a point with the original law. A time-one invariant input gives a flow-invariant
output. The average fixes flow-invariant inputs, so every flow-invariant probability arises in
this way.
-/

public section

open Filter Function MeasureTheory Set intervalIntegral
open scoped ENNReal

namespace TauCeti

section Invariant

variable {τ X : Type*} [TopologicalSpace τ] [AddZero τ] [TopologicalSpace X] [MeasurableSpace X]

/-- The probabilities invariant under every time map of the flow. -/
def flowInvariantProbabilities (ϕ : Flow τ X) : Set (ProbabilityMeasure X) :=
  ⋂ t : τ, invariantProbabilities (ϕ t)

@[simp]
theorem mem_flowInvariantProbabilities {ϕ : Flow τ X} {ν : ProbabilityMeasure X} :
    ν ∈ flowInvariantProbabilities ϕ ↔ ∀ t, MeasurePreserving (ϕ t) ν ν := by
  simp [flowInvariantProbabilities]

theorem flowInvariantProbabilities_subset_invariantProbabilities (ϕ : Flow τ X) (t : τ) :
    flowInvariantProbabilities ϕ ⊆ invariantProbabilities (ϕ t) :=
  iInter_subset _ t

/-- The flow-invariant probabilities form a closed subset of the weak probability space. -/
theorem isClosed_flowInvariantProbabilities [BorelSpace X] [HasOuterApproxClosed X] (ϕ : Flow τ X) :
    IsClosed (flowInvariantProbabilities ϕ) := by
  exact isClosed_iInter fun t ↦ isClosed_invariantProbabilities (ϕ.continuous_toFun t)

/-- On a compact Hausdorff space with outer approximation by closed sets, the flow-invariant
probabilities form a compact subset of the weak probability space. -/
theorem isCompact_flowInvariantProbabilities [BorelSpace X] [HasOuterApproxClosed X]
    [CompactSpace X] [T2Space X] (ϕ : Flow τ X) : IsCompact (flowInvariantProbabilities ϕ) :=
  (isClosed_flowInvariantProbabilities ϕ).isCompact

/-- Flow-invariant probabilities, viewed as measures, form a convex set. -/
theorem convex_flowInvariantProbabilities (ϕ : Flow τ X) :
    Convex ℝ≥0∞ (((↑) : ProbabilityMeasure X → Measure X) '' flowInvariantProbabilities ϕ) := by
  rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ a b ha hb hab
  have h (t : τ) := convex_setOf_measurePreserving (T := ϕ t)
    (x := (μ : Measure X)) ⟨mem_flowInvariantProbabilities.1 hμ t, inferInstance⟩
    (y := (ν : Measure X)) ⟨mem_flowInvariantProbabilities.1 hν t, inferInstance⟩ ha hb hab
  exact ⟨⟨_, (h 0).2⟩, mem_flowInvariantProbabilities.2 (fun t ↦ (h t).1), rfl⟩

end Invariant

section RealFlow

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (ϕ : Flow ℝ X)

/-- A continuous real flow induces a jointly measurable additive action. -/
theorem measurableVAdd₂_toAddAction_flow :
    @MeasurableVAdd₂ ℝ X ϕ.toAddAction.toVAdd inferInstance inferInstance :=
  @MeasurableVAdd₂.mk ℝ X ϕ.toAddAction.toVAdd _ _ ϕ.cont'.measurable

private theorem isProbabilityMeasure_volume_restrict_Ioc_zero_one :
    IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Ioc]⟩

/-- Average the pushforwards of a probability under the time maps over the unit interval. -/
noncomputable def flowAverage (ν : ProbabilityMeasure X) : ProbabilityMeasure X := by
  let _ := isProbabilityMeasure_volume_restrict_Ioc_zero_one
  exact ⟨((volume.restrict (Ioc (0 : ℝ) 1)).prod (ν : Measure X)).map
      (Function.uncurry ϕ.toFun),
    (Measure.isProbabilityMeasure_map_iff ϕ.cont'.measurable.aemeasurable).2 inferInstance⟩

/-- The flow average as a pushforward of the product probability. -/
theorem coe_flowAverage (ν : ProbabilityMeasure X) :
    (flowAverage ϕ ν : Measure X) =
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (ν : Measure X)).map
        (Function.uncurry ϕ.toFun) := by
  unfold flowAverage
  rfl

variable [CompactSpace X]

private theorem integrable_comp_flow_prod (F : C(X, ℝ)) (ν : ProbabilityMeasure X) :
    Integrable (fun z : ℝ × X ↦ F (ϕ z.1 z.2))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (ν : Measure X)) := by
  let _ := isProbabilityMeasure_volume_restrict_Ioc_zero_one
  exact (integrable_const ‖F‖).mono' (F.continuous.comp ϕ.cont').aestronglyMeasurable
    (Eventually.of_forall fun z ↦ F.norm_coe_le_norm _)

/-- A continuous test function integrates against the flow average as the time average of its
integrals against the time pushforwards. -/
theorem integral_flowAverage_eq_intervalIntegral (F : C(X, ℝ)) (ν : ProbabilityMeasure X) :
    (∫ x, F x ∂(flowAverage ϕ ν : Measure X)) =
      ∫ s in (0 : ℝ)..1, ∫ x, F (ϕ s x) ∂(ν : Measure X) := by
  rw [coe_flowAverage, integral_map ϕ.cont'.measurable.aemeasurable
    F.continuous.aestronglyMeasurable, integral_of_le zero_le_one]
  exact integral_prod _ (integrable_comp_flow_prod ϕ F ν)

/-- A continuous test function integrates against the flow average as the integral of its
unit-time orbit average under the input law. -/
theorem integral_flowAverage_eq_integral_intervalIntegral (F : C(X, ℝ))
    (ν : ProbabilityMeasure X) :
    (∫ x, F x ∂(flowAverage ϕ ν : Measure X)) =
      ∫ x, (∫ s in (0 : ℝ)..1, F (ϕ s x)) ∂(ν : Measure X) := by
  rw [coe_flowAverage, integral_map ϕ.cont'.measurable.aemeasurable
    F.continuous.aestronglyMeasurable]
  simp_rw [integral_of_le zero_le_one]
  exact integral_prod_symm _ (integrable_comp_flow_prod ϕ F ν)

/-- Flow averaging is continuous in the weak topology. -/
theorem continuous_flowAverage : Continuous (flowAverage ϕ) := by
  refine ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.2 fun F ↦ ?_
  simp_rw [integral_flowAverage_eq_integral_intervalIntegral]
  have hF : Continuous fun x ↦ ∫ s in (0 : ℝ)..1, F (ϕ s x) :=
    continuous_parametric_intervalIntegral_of_continuous' (f := fun x s ↦ F (ϕ s x))
      (F.continuous.comp (ϕ.continuous continuous_snd continuous_fst)) 0 1
  exact ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_, hF⟩ : C(X, ℝ))

omit [CompactSpace X] in
private theorem integral_comp_flow_eq_of_measurePreserving (F : C(X, ℝ))
    {ν : ProbabilityMeasure X} {t : ℝ} (h : MeasurePreserving (ϕ t) ν ν) :
    (∫ x, F (ϕ t x) ∂(ν : Measure X)) = ∫ x, F x ∂(ν : Measure X) := by
  rw [← integral_map h.measurable.aemeasurable F.continuous.aestronglyMeasurable, h.map_eq]

variable [HasOuterApproxClosed X]

/-- Averaging a time-one invariant probability gives a probability invariant under the whole
flow. -/
theorem flowAverage_mem_flowInvariantProbabilities {ν : ProbabilityMeasure X}
    (hν : ν ∈ invariantProbabilities (ϕ 1)) :
    flowAverage ϕ ν ∈ flowInvariantProbabilities ϕ := by
  refine mem_flowInvariantProbabilities.2 fun t ↦ ?_
  refine ⟨(ϕ.continuous_toFun t).measurable, ?_⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F ↦ ?_
  rw [integral_map (ϕ.continuous_toFun t).measurable.aemeasurable
    F.continuous.aestronglyMeasurable]
  let F' : C(X, ℝ) := ⟨F, F.continuous⟩
  let G : C(X, ℝ) := F'.comp ⟨ϕ t, ϕ.continuous_toFun t⟩
  -- Bundle both test functions to apply the flow-average integration identity.
  change (∫ x, G x ∂(flowAverage ϕ ν : Measure X)) =
    ∫ x, F' x ∂(flowAverage ϕ ν : Measure X)
  rw [integral_flowAverage_eq_intervalIntegral, integral_flowAverage_eq_intervalIntegral]
  let g (s : ℝ) := ∫ x, F' (ϕ s x) ∂(ν : Measure X)
  have hper : Periodic g 1 := by
    intro s
    simp only [g, ϕ.map_add]
    exact integral_comp_flow_eq_of_measurePreserving ϕ
      (F'.comp ⟨ϕ s, ϕ.continuous_toFun s⟩) (mem_invariantProbabilities.1 hν)
  have hcomp (s : ℝ) : (∫ x, G (ϕ s x) ∂(ν : Measure X)) = g (s + t) := by
    simp only [G, F', g, ContinuousMap.comp_apply, ContinuousMap.coe_mk, add_comm s t, ϕ.map_add]
  simp_rw [hcomp, integral_comp_add_right, zero_add, add_comm (1 : ℝ) t]
  simpa only [zero_add] using hper.intervalIntegral_add_eq t 0

/-- A probability already invariant under the flow is unchanged by flow averaging. -/
theorem flowAverage_eq_self_of_mem {ν : ProbabilityMeasure X}
    (hν : ν ∈ flowInvariantProbabilities ϕ) : flowAverage ϕ ν = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F ↦ ?_
  let F' : C(X, ℝ) := ⟨F, F.continuous⟩
  -- Apply the integration identity to the continuous map underlying the test function.
  change (∫ x, F' x ∂(flowAverage ϕ ν : Measure X)) = ∫ x, F' x ∂(ν : Measure X)
  rw [integral_flowAverage_eq_intervalIntegral]
  have hF (t : ℝ) := integral_comp_flow_eq_of_measurePreserving ϕ F'
    (mem_flowInvariantProbabilities.1 hν t)
  simp_rw [hF]
  simp

/-- The flow averaging map takes the time-one invariant probabilities onto the flow-invariant
probabilities. -/
theorem image_flowAverage_invariantProbabilities :
    flowAverage ϕ '' invariantProbabilities (ϕ 1) = flowInvariantProbabilities ϕ := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨ν, hν, rfl⟩
    exact flowAverage_mem_flowInvariantProbabilities ϕ hν
  · intro ν hν
    exact ⟨ν, flowInvariantProbabilities_subset_invariantProbabilities ϕ 1 hν,
      flowAverage_eq_self_of_mem ϕ hν⟩

/-- Every real flow on a nonempty compact Hausdorff space with outer approximation by closed
sets admits an invariant probability. -/
theorem flowInvariantProbabilities_nonempty [T2Space X] [Nonempty X] :
    (flowInvariantProbabilities ϕ).Nonempty := by
  rw [← image_flowAverage_invariantProbabilities]
  exact (invariantProbabilities_nonempty (ϕ.continuous_toFun 1)).image _

end RealFlow

end TauCeti
