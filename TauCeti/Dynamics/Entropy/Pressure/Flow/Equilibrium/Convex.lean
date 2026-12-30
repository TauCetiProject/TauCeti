/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Basic
public import TauCeti.Dynamics.Flow.InvariantProbabilities.Components
public import TauCeti.Probability.Kernel.ProbabilityMeasure
import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Convex
import TauCeti.Dynamics.Ergodic.Factor.KernelProduct
import TauCeti.Dynamics.Flow.InvariantProbabilities.Extreme
import TauCeti.Probability.Kernel.UniqueComponent

/-!
# The convex structure of the set of equilibrium states of a flow

Let `ϕ` be a continuous real flow on a compact metric space and `F` a continuous potential. The
equilibrium states of `ϕ` for `F` are the flow-invariant probabilities that are equilibrium states
of the time-one map for the time-one potential, so the results for maps in
`TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Convex` give the analogues for flows.

* `Flow.convex_setOf_isFlowEquilibriumState`: the equilibrium states form a convex set of measures.

If the time-one map has finite topological entropy:

* `Flow.isExtreme_setOf_isFlowEquilibriumState` and
  `Flow.mem_extremePoints_setOf_isFlowEquilibriumState_iff`: the equilibrium states are a face of
  the flow-invariant probabilities, and the extreme ones are those ergodic for the flow. The
  time-one map need not be ergodic for them.
* `Flow.isFlowEquilibriumState_iff_ae_componentKernel`: a probability is an equilibrium
  state exactly when almost every one of its ergodic components is.
* `Flow.existsUnique_isFlowEquilibriumState_iff`: there is a unique equilibrium state exactly when
  there is a unique ergodic one.
* `Flow.IsFlowEquilibriumState.of_eq_add`: a probability measure obtained by normalizing a
  flow-invariant summand of an equilibrium state is an equilibrium state.

## References

* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  1982, Theorem 9.13, for maps.
-/

public section

open Dynamics MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal

namespace Flow

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {ϕ : Flow ℝ X}

/-- The equilibrium states of a flow are the flow-invariant equilibrium states of its time-one
map. -/
private theorem image_setOf_isFlowEquilibriumState (F : C(X, ℝ)) :
    ((↑) : ProbabilityMeasure X → Measure X) '' {ν | IsFlowEquilibriumState ϕ F ν} =
      ((↑) : ProbabilityMeasure X → Measure X) '' flowInvariantProbabilities ϕ ∩
        ((↑) : ProbabilityMeasure X → Measure X) ''
          {ν | IsEquilibriumState (ϕ 1) (flowTimeOnePotential ϕ F) ν} := by
  rw [← image_inter ProbabilityMeasure.toMeasure_injective]
  exact congrArg _ (Set.ext fun ν ↦ isFlowEquilibriumState_iff_timeOne)

/-- **The set of equilibrium states of a flow is convex**, as a set of measures over `ℝ≥0∞`. The
entropy may be infinite. -/
theorem convex_setOf_isFlowEquilibriumState (F : C(X, ℝ)) :
    Convex ℝ≥0∞
      (((↑) : ProbabilityMeasure X → Measure X) '' {ν | IsFlowEquilibriumState ϕ F ν}) := by
  rw [image_setOf_isFlowEquilibriumState]
  exact (convex_flowInvariantProbabilities ϕ).inter
    (convex_setOf_isEquilibriumState ⟨_, continuous_flowTimeOnePotential ϕ F⟩)

/-- **The equilibrium states of a flow are a face of the flow-invariant probabilities** when the
time-one map has finite topological entropy. -/
theorem isExtreme_setOf_isFlowEquilibriumState (F : C(X, ℝ))
    (hfin : coverEntropy (ϕ 1) univ < ⊤) :
    IsExtreme ℝ≥0∞ (((↑) : ProbabilityMeasure X → Measure X) '' flowInvariantProbabilities ϕ)
      (((↑) : ProbabilityMeasure X → Measure X) '' {ν | IsFlowEquilibriumState ϕ F ν}) := by
  rw [image_setOf_isFlowEquilibriumState]
  have h := isExtreme_setOf_isEquilibriumState (ϕ.continuous_toFun 1)
    ⟨_, continuous_flowTimeOnePotential ϕ F⟩ hfin
  have hsub := image_mono (f := ((↑) : ProbabilityMeasure X → Measure X))
    (flowInvariantProbabilities_subset_invariantProbabilities ϕ 1)
  exact ⟨inter_subset_left, fun μ₁ h₁ μ₂ h₂ ν hν hseg ↦
    ⟨h₁, h.left_mem_of_mem_openSegment (hsub h₁) (hsub h₂) hν.2 hseg⟩⟩

/-- **The extreme equilibrium states of a flow are those ergodic for the flow** when the time-one
map has finite topological entropy. -/
theorem mem_extremePoints_setOf_isFlowEquilibriumState_iff (F : C(X, ℝ))
    (hfin : coverEntropy (ϕ 1) univ < ⊤) {ν : ProbabilityMeasure X} :
    (ν : Measure X) ∈ extremePoints ℝ≥0∞
        (((↑) : ProbabilityMeasure X → Measure X) '' {ν | IsFlowEquilibriumState ϕ F ν}) ↔
      IsFlowEquilibriumState ϕ F ν ∧
        @ErgodicVAdd ℝ X ϕ.toAddAction.toVAdd _ (ν : Measure X) := by
  rw [(isExtreme_setOf_isFlowEquilibriumState F hfin).extremePoints_eq, mem_inter_iff,
    mem_extremePoints_flowInvariantProbabilities_iff,
    ProbabilityMeasure.toMeasure_injective.mem_set_image, mem_ofPred_eq]

/-- **Ergodic components of equilibrium states of a flow.** If the time-one map has finite
topological entropy, a probability is an equilibrium state exactly when almost every one of its
ergodic components is. -/
theorem isFlowEquilibriumState_iff_ae_componentKernel (F : C(X, ℝ))
    (hfin : coverEntropy (ϕ 1) univ < ⊤) {ν : ProbabilityMeasure X} :
    IsFlowEquilibriumState ϕ F ν ↔ ∀ᵐ x ∂(ν : Measure X), IsFlowEquilibriumState ϕ F
      ((componentKernel ϕ (ν : Measure X)).probabilityMeasure x) := by
  have hcomp := componentKernel_comp ϕ (ν : Measure X)
  have hiff (hinv : ∀ᵐ x ∂(ν : Measure X), ∀ t : ℝ, MeasurePreserving (ϕ t)
      (componentKernel ϕ (ν : Measure X) x) (componentKernel ϕ (ν : Measure X) x)) :
      IsFlowEquilibriumState ϕ F ν ↔ ∀ᵐ x ∂(ν : Measure X), IsFlowEquilibriumState ϕ F
        ((componentKernel ϕ (ν : Measure X)).probabilityMeasure x) := by
    have hν : ν ∈ flowInvariantProbabilities ϕ := mem_flowInvariantProbabilities.2 fun t ↦ by
      have h := measurePreserving_kernel_comp_of_ae (ϕ.continuous_toFun t).measurable
        (hinv.mono fun x hx ↦ hx t)
      rwa [hcomp] at h
    rw [isFlowEquilibriumState_iff_timeOne, and_iff_right hν]
    refine (isEquilibriumState_iff_ae_of_comp_eq (ϕ.continuous_toFun 1)
      ⟨_, continuous_flowTimeOnePotential ϕ F⟩ hfin (hinv.mono fun x hx ↦ hx 1)
      hcomp).trans (Filter.eventually_congr ?_)
    filter_upwards [hinv] with x hx
    rw [isFlowEquilibriumState_iff_timeOne, mem_flowInvariantProbabilities,
      Kernel.probabilityMeasure_toMeasure, and_iff_right hx, ContinuousMap.coe_mk]
  refine ⟨fun h ↦ (hiff <|
    ae_measurePreserving_componentKernel h.mem_flowInvariantProbabilities).1 h,
    fun h ↦ (hiff (h.mono fun x hx ↦ ?_)).2 h⟩
  simpa only [mem_flowInvariantProbabilities, Kernel.probabilityMeasure_toMeasure] using
    hx.mem_flowInvariantProbabilities

/-- If the time-one map has finite topological entropy, almost every ergodic component of an
equilibrium state of a flow is an ergodic equilibrium state. -/
theorem IsFlowEquilibriumState.ae_componentKernel {F : C(X, ℝ)}
    (hfin : coverEntropy (ϕ 1) univ < ⊤) {ν : ProbabilityMeasure X}
    (h : IsFlowEquilibriumState ϕ F ν) :
    ∀ᵐ x ∂(ν : Measure X), IsFlowEquilibriumState ϕ F
        ((componentKernel ϕ (ν : Measure X)).probabilityMeasure x) ∧
      @ErgodicVAdd ℝ X ϕ.toAddAction.toVAdd _ (componentKernel ϕ (ν : Measure X) x) :=
  ((isFlowEquilibriumState_iff_ae_componentKernel F hfin).1 h).and
    (ae_ergodicVAdd_componentKernel h.mem_flowInvariantProbabilities)

/-- **Uniqueness of equilibrium states of a flow.** If the time-one map has finite topological
entropy, a potential has a unique equilibrium state exactly when it has a unique one that is ergodic
for the flow. -/
theorem existsUnique_isFlowEquilibriumState_iff (F : C(X, ℝ))
    (hfin : coverEntropy (ϕ 1) univ < ⊤) :
    (∃! ν, IsFlowEquilibriumState ϕ F ν) ↔
      ∃! ν : ProbabilityMeasure X, IsFlowEquilibriumState ϕ F ν ∧
        @ErgodicVAdd ℝ X ϕ.toAddAction.toVAdd _ (ν : Measure X) := by
  refine Probability.existsUnique_iff_existsUnique_and fun ν hν ↦
    ⟨componentKernel ϕ (ν : Measure X), inferInstance, componentKernel_comp ϕ (ν : Measure X), ?_⟩
  simpa only [Kernel.probabilityMeasure_toMeasure] using hν.ae_componentKernel hfin

/-- **Normalized invariant summands of flow equilibrium states.** When the time-one map has finite
topological entropy, let a flow equilibrium state `ν` be the sum `ν₁ + ν₂` of a flow-invariant
measure `ν₁` and another measure. If `ρ` is a probability measure with
`(ρ : Measure X) = (ν₁ univ)⁻¹ • ν₁` (so in particular `ν₁ ≠ 0`), then `ρ` is a flow equilibrium
state. -/
theorem IsFlowEquilibriumState.of_eq_add {F : C(X, ℝ)} (hfin : coverEntropy (ϕ 1) univ < ⊤)
    {ν : ProbabilityMeasure X} (hν : IsFlowEquilibriumState ϕ F ν)
    {ν₁ ν₂ : Measure X} (h₁ : ∀ t : ℝ, MeasurePreserving (ϕ t) ν₁ ν₁)
    (hdec : (ν : Measure X) = ν₁ + ν₂)
    {ρ : ProbabilityMeasure X} (hρ : (ρ : Measure X) = (ν₁ univ)⁻¹ • ν₁) :
    IsFlowEquilibriumState ϕ F ρ := by
  rw [isFlowEquilibriumState_iff_timeOne]
  refine ⟨Flow.mem_flowInvariantProbabilities.2 fun t ↦ hρ ▸ (h₁ t).smul_measure _, ?_⟩
  have hν₁ : IsEquilibriumState (ϕ 1)
      (⟨flowTimeOnePotential ϕ F, continuous_flowTimeOnePotential ϕ F⟩ : C(X, ℝ)) ν :=
    (isFlowEquilibriumState_iff_timeOne.1 hν).2
  exact hν₁.of_eq_add (ϕ.continuous_toFun 1) hfin (h₁ 1) hdec hρ

end Flow
