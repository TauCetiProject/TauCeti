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
public import TauCeti.Dynamics.Flow.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw
import TauCeti.Dynamics.Flow.Orbit.Integral
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Invariant probabilities of continuous flows

A flow-invariant probability is preserved by every time map. The flow average of a probability
for a real flow is obtained by choosing a time uniformly in the unit interval and applying that
time map to a point with the original law. A time-one invariant input gives a flow-invariant
output. The average fixes flow-invariant inputs, so every flow-invariant probability arises in
this way.

Two mutually singular measures preserved by the flow are separated by a flow-invariant measurable
set (`Flow.exists_measurableSet_forall_preimage_eq_of_mutuallySingular`).
-/

public section

open Filter Function MeasureTheory Set TauCeti intervalIntegral
open scoped ENNReal

namespace Flow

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

/-- A nonzero constant rescaling of time does not change the flow-invariant probabilities. -/
@[simp]
theorem flowInvariantProbabilities_timeChange {κ X : Type*} [TopologicalSpace κ]
    [DivisionSemiring κ] [ContinuousMul κ] [TopologicalSpace X] [MeasurableSpace X]
    (ϕ : Flow κ X) {c : κ} (hc : c ≠ 0) :
    flowInvariantProbabilities (ϕ.timeChange c) = flowInvariantProbabilities ϕ := by
  simp only [flowInvariantProbabilities, timeChange_apply]
  exact (mul_left_surjective₀ hc).iInter_comp (fun t ↦ invariantProbabilities (ϕ t))

section RealFlow

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (ϕ : Flow ℝ X)

/-- A continuous real flow induces a jointly measurable additive action. -/
theorem measurableVAdd₂_toAddAction_flow :
    @MeasurableVAdd₂ ℝ X ϕ.toAddAction.toVAdd inferInstance inferInstance :=
  @MeasurableVAdd₂.mk ℝ X ϕ.toAddAction.toVAdd _ _ ϕ.cont'.measurable

/-- Average the pushforwards of a probability under the time maps over the unit interval. -/
noncomputable def flowAverage (ν : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨((volume.restrict (Ioc (0 : ℝ) 1)).prod (ν : Measure X)).map
      (Function.uncurry ϕ.toFun),
    (Measure.isProbabilityMeasure_map_iff ϕ.cont'.measurable.aemeasurable).2 inferInstance⟩

/-- The flow average as a pushforward of the product probability. -/
theorem coe_flowAverage (ν : ProbabilityMeasure X) :
    (flowAverage ϕ ν : Measure X) =
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (ν : Measure X)).map
        (Function.uncurry ϕ.toFun) := by
  unfold flowAverage
  rfl

/-- **Mutually singular flow-invariant measures are separated by a flow-invariant set.** If two
s-finite measures `μ` and `ν` are preserved by every time map of a continuous real flow and are
mutually singular, then some measurable set invariant under every time map has `μ`-measure zero and
a `ν`-null complement. -/
theorem exists_measurableSet_forall_preimage_eq_of_mutuallySingular {μ ν : Measure X}
    [SFinite μ] [SFinite ν] (hμ : ∀ t, MeasurePreserving (ϕ t) μ μ)
    (hν : ∀ t, MeasurePreserving (ϕ t) ν ν) (h : μ ⟂ₘ ν) :
    ∃ s, MeasurableSet s ∧ (∀ t, ϕ t ⁻¹' s = s) ∧ μ s = 0 ∧ ν sᶜ = 0 := by
  obtain ⟨A, hA, hμA, hνA⟩ := h
  -- By Fubini, a measure preserved by the flow for which `B` is null gives no mass to the pairs
  -- `(x, u)` with `ϕ u x ∈ B`.
  have hnull (ρ : Measure X) [SFinite ρ] (hρ : ∀ t, MeasurePreserving (ϕ t) ρ ρ) {B : Set X}
      (hB : MeasurableSet B) (hρB : ρ B = 0) :
      (ρ.prod volume) ((fun p : X × ℝ ↦ ϕ p.2 p.1) ⁻¹' B) = 0 := by
    have hm := (ϕ.continuous continuous_snd continuous_fst).measurable hB
    rw [Measure.prod_apply_symm hm, lintegral_eq_zero_iff (measurable_measure_prodMk_right hm)]
    refine Eventually.of_forall fun u ↦ ?_
    simp only [preimage_preimage]
    rw [Pi.zero_apply, (hρ u).measure_preimage hB.nullMeasurableSet, hρB]
  -- `E` is the set of pairs `(x, u)` with `ϕ u x ∈ A`, and `f x` the time that `x` spends in `A`.
  set E : Set (X × ℝ) := (fun p : X × ℝ ↦ ϕ p.2 p.1) ⁻¹' A
  have hEm : MeasurableSet E := (ϕ.continuous continuous_snd continuous_fst).measurable hA
  set f : X → ℝ≥0∞ := fun x ↦ volume (Prod.mk x ⁻¹' E) with hf
  have hfx (x : X) : Prod.mk x ⁻¹' E = {u | ϕ u x ∈ A} := rfl
  refine ⟨{x | f x ≠ 0}, (measurable_measure_prodMk_left hEm) (measurableSet_singleton 0).compl,
    fun t ↦ ?_, ?_, ?_⟩
  · -- The time spent in `A` is invariant under translation of time.
    ext x
    have : {u | ϕ u (ϕ t x) ∈ A} = (· + t) ⁻¹' {u | ϕ u x ∈ A} := by
      ext u
      simp [ϕ.map_add]
    simp only [mem_preimage, mem_ofPred_eq, hf, hfx, this, measure_preimage_add_right]
  · -- `μ`-almost every point spends no time in `A`.
    exact ae_iff.1 ((Measure.measure_prod_null hEm).1 (hnull μ hμ hA hμA))
  · -- `ν`-almost every point spends almost all of the time in `A`.
    have hprod : (ν.prod volume) Eᶜ = 0 := by
      rw [← preimage_compl]
      exact hnull ν hν hA.compl hνA
    refine measure_mono_null (fun x hx ↦ ?_)
      (ae_iff.1 ((Measure.measure_prod_null hEm.compl).1 hprod))
    simp only [mem_compl_iff, mem_ofPred_eq, not_not, hf] at hx
    intro hx'
    have := measure_univ_le_add_compl (μ := volume) (Prod.mk x ⁻¹' E)
    rw [Real.volume_univ, hx, zero_add, ← preimage_compl] at this
    exact ENNReal.top_ne_zero (top_le_iff.1 (this.trans_eq hx')).symm

variable [CompactSpace X]

private theorem integrable_comp_flow_prod (F : C(X, ℝ)) (ν : ProbabilityMeasure X) :
    Integrable (fun z : ℝ × X ↦ F (ϕ z.1 z.2))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (ν : Measure X)) := by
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
  exact ProbabilityMeasure.continuous_integral_of_compactSpace
    (⟨_, hF⟩ : C(X, ℝ))

omit [CompactSpace X] in
/-- A probability already invariant under the flow is unchanged by flow averaging. -/
theorem flowAverage_eq_self_of_mem {ν : ProbabilityMeasure X}
    (hν : ν ∈ flowInvariantProbabilities ϕ) : flowAverage ϕ ν = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  rw [coe_flowAverage, Measure.map_apply ϕ.cont'.measurable hs,
    Measure.prod_apply (ϕ.cont'.measurable hs)]
  have happly (t : ℝ) :
      (ν : Measure X) (Prod.mk t ⁻¹' (uncurry ϕ.toFun ⁻¹' s)) = (ν : Measure X) s :=
    (mem_flowInvariantProbabilities.1 hν t).measure_preimage hs.nullMeasurableSet
  simp only [happly, lintegral_const, measure_univ, mul_one]

/-- For a flow-invariant probability `ν`, the integral of the orbit integral
`x ↦ ∫ s in 0..t, F (ϕ s x)` equals `t` times the integral of `F`. -/
theorem integral_intervalIntegral_eq_mul_integral (F : C(X, ℝ)) {ν : ProbabilityMeasure X}
    (hν : ν ∈ flowInvariantProbabilities ϕ) (t : ℝ) :
    (∫ x, (∫ s in (0 : ℝ)..t, F (ϕ s x)) ∂(ν : Measure X)) = t * ∫ x, F x ∂(ν : Measure X) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hν' : ν ∈ flowInvariantProbabilities (ϕ.timeChange t) := by
    rwa [flowInvariantProbabilities_timeChange ϕ ht]
  have havg := integral_flowAverage_eq_integral_intervalIntegral (ϕ.timeChange t) (t • F) ν
  rw [flowAverage_eq_self_of_mem _ hν'] at havg
  have hpot (x : X) :
      (∫ s in (0 : ℝ)..1, (t • F) (ϕ.timeChange t s x)) = ∫ s in (0 : ℝ)..t, F (ϕ s x) := by
    simpa only [smul_apply, mul_zero, mul_one] using ϕ.intervalIntegral_comp_timeChange F t 0 1 x
  calc (∫ x, (∫ s in (0 : ℝ)..t, F (ϕ s x)) ∂(ν : Measure X))
      = ∫ x, (∫ s in (0 : ℝ)..1, (t • F) (ϕ.timeChange t s x)) ∂(ν : Measure X) := by
        simp_rw [hpot]
    _ = ∫ x, (t • F) x ∂(ν : Measure X) := havg.symm
    _ = t * ∫ x, F x ∂(ν : Measure X) := by
        simp only [smul_apply, smul_eq_mul, MeasureTheory.integral_const_mul]

/-- If the orbit integral of a continuous `G` over `[0, t]`, `t ≠ 0`, is the increment
`u (ϕ t x) - u x` of a `ν`-integrable function `u`, then `G` has zero integral against the
flow-invariant probability `ν`. -/
theorem integral_eq_zero_of_sub_eq_intervalIntegral {u : X → ℝ} {G : C(X, ℝ)} {t : ℝ} (ht : t ≠ 0)
    (h : ∀ x, u (ϕ t x) - u x = ∫ s in (0 : ℝ)..t, G (ϕ s x))
    {ν : ProbabilityMeasure X} (hν : ν ∈ flowInvariantProbabilities ϕ)
    (hu : Integrable u (ν : Measure X)) :
    ∫ x, G x ∂(ν : Measure X) = 0 := by
  have hm := integral_intervalIntegral_eq_mul_integral ϕ G hν t
  have hmp := mem_flowInvariantProbabilities.1 hν t
  have hu' : Integrable (fun x ↦ u (ϕ t x)) (ν : Measure X) :=
    hmp.integrable_comp_of_integrable hu
  have hcomp : ∫ x, u (ϕ t x) ∂(ν : Measure X) = ∫ x, u x ∂(ν : Measure X) :=
    hmp.hasLaw.integral_comp hu.aestronglyMeasurable
  simp_rw [← h] at hm
  rw [integral_sub hu' hu, hcomp, sub_self] at hm
  exact (mul_eq_zero.1 hm.symm).resolve_left ht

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
    exact (mem_invariantProbabilities.1 hν).hasLaw.integral_comp
      (F'.continuous.comp (ϕ.continuous_toFun s)).aestronglyMeasurable
  have hcomp (s : ℝ) : (∫ x, G (ϕ s x) ∂(ν : Measure X)) = g (s + t) := by
    simp only [G, F', g, ContinuousMap.comp_apply, ContinuousMap.coe_mk, add_comm s t, ϕ.map_add]
  simp_rw [hcomp, integral_comp_add_right, zero_add, add_comm (1 : ℝ) t]
  simpa only [zero_add] using hper.intervalIntegral_add_eq t 0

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

end Flow
