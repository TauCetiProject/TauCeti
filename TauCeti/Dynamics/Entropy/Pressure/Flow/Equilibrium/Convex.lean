/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium
public import TauCeti.Dynamics.Flow.InvariantProbabilities.Components
import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Convex
import TauCeti.Dynamics.Flow.InvariantProbabilities.Extreme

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
* `Flow.isFlowEquilibriumState_iff_ae_componentKernel`: a flow-invariant probability is an
  equilibrium state exactly when almost every one of its ergodic components is.
* `Flow.existsUnique_isFlowEquilibriumState_iff`: there is a unique equilibrium state exactly when
  there is a unique ergodic one.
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
topological entropy, a flow-invariant probability is an equilibrium state exactly when almost every
one of its ergodic components is. -/
theorem isFlowEquilibriumState_iff_ae_componentKernel (F : C(X, ℝ))
    (hfin : coverEntropy (ϕ 1) univ < ⊤) {ν : ProbabilityMeasure X}
    (hν : ν ∈ flowInvariantProbabilities ϕ) :
    IsFlowEquilibriumState ϕ F ν ↔ ∀ᵐ x ∂(ν : Measure X), IsFlowEquilibriumState ϕ F
      (⟨componentKernel ϕ (ν : Measure X) x, inferInstance⟩ : ProbabilityMeasure X) := by
  have hinv := ae_measurePreserving_componentKernel hν
  rw [isFlowEquilibriumState_iff_timeOne, and_iff_right hν]
  refine (isEquilibriumState_iff_ae_of_comp_eq (ϕ.continuous_toFun 1)
    ⟨_, continuous_flowTimeOnePotential ϕ F⟩ hfin (hinv.mono fun x hx ↦ hx 1)
    (componentKernel_comp ϕ (ν : Measure X))).trans (Filter.eventually_congr ?_)
  filter_upwards [hinv] with x hx
  let ξ : ProbabilityMeasure X := ⟨componentKernel ϕ (ν : Measure X) x, inferInstance⟩
  have hξ : ξ ∈ flowInvariantProbabilities ϕ := mem_flowInvariantProbabilities.2 hx
  exact (and_iff_right hξ).symm.trans isFlowEquilibriumState_iff_timeOne.symm

/-- If the time-one map has finite topological entropy, almost every ergodic component of an
equilibrium state of a flow is an ergodic equilibrium state. -/
theorem IsFlowEquilibriumState.ae_componentKernel {F : C(X, ℝ)}
    (hfin : coverEntropy (ϕ 1) univ < ⊤) {ν : ProbabilityMeasure X}
    (h : IsFlowEquilibriumState ϕ F ν) :
    ∀ᵐ x ∂(ν : Measure X), IsFlowEquilibriumState ϕ F
        (⟨componentKernel ϕ (ν : Measure X) x, inferInstance⟩ : ProbabilityMeasure X) ∧
      @ErgodicVAdd ℝ X ϕ.toAddAction.toVAdd _ (componentKernel ϕ (ν : Measure X) x) :=
  ((isFlowEquilibriumState_iff_ae_componentKernel F hfin h.mem_flowInvariantProbabilities).1 h).and
    (ae_ergodicVAdd_componentKernel h.mem_flowInvariantProbabilities)

/-- **Uniqueness of equilibrium states of a flow.** If the time-one map has finite topological
entropy, a potential has a unique equilibrium state exactly when it has a unique one that is ergodic
for the flow. -/
theorem existsUnique_isFlowEquilibriumState_iff (F : C(X, ℝ))
    (hfin : coverEntropy (ϕ 1) univ < ⊤) :
    (∃! ν, IsFlowEquilibriumState ϕ F ν) ↔
      ∃! ν : ProbabilityMeasure X, IsFlowEquilibriumState ϕ F ν ∧
        @ErgodicVAdd ℝ X ϕ.toAddAction.toVAdd _ (ν : Measure X) := by
  constructor
  · rintro ⟨ν, hν, huniq⟩
    obtain ⟨x, hx⟩ := (hν.ae_componentKernel hfin).exists
    exact ⟨_, hx, fun η h ↦ (huniq η h.1).trans (huniq _ hx.1).symm⟩
  · rintro ⟨ν, hν, huniq⟩
    refine ⟨ν, hν.1, fun η hη ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
    ext s hs
    have h : ∀ᵐ x ∂(η : Measure X), componentKernel ϕ (η : Measure X) x s =
        (ν : Measure X) s := by
      filter_upwards [hη.ae_componentKernel hfin] with x hx
      exact congrArg (fun ξ : ProbabilityMeasure X ↦ (ξ : Measure X) s) (huniq _ hx)
    rw [← componentKernel_comp ϕ (η : Measure X), Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_congr_ae h, lintegral_const, measure_univ, mul_one]

end Flow
