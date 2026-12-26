/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Dynamics.Ergodic.Action.ComponentKernel
public import TauCeti.Dynamics.Flow.InvariantProbabilities.Basic
import TauCeti.Dynamics.Ergodic.Action.Decomposition
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.Probability.Kernel.ConditionalExpectation

/-!
# Ergodic components of continuous real flows

For a continuous real flow `ϕ` on a standard Borel space and a finite measure `ν`,
`Flow.componentKernel ϕ ν x` is the law of a point conditioned on the σ-algebra of the sets that
are `ν`-almost invariant under every time map. The average of the components is `ν`
(`Flow.componentKernel_comp`). If `ν` is a flow-invariant probability, almost every component is a
flow-invariant probability that is ergodic for the flow
(`Flow.ae_measurePreserving_componentKernel`, `Flow.ae_ergodicVAdd_componentKernel`).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal

namespace Flow

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [StandardBorelSpace X]
  (ϕ : Flow ℝ X)

/-- The ergodic components of a finite measure under a real flow: the law of a point conditioned on
the sets that are almost invariant under every time map. -/
noncomputable def componentKernel (ν : Measure X) [IsFiniteMeasure ν] : Kernel X X :=
  let : AddAction ℝ X := ϕ.toAddAction
  (actionComponentKernel (Multiplicative ℝ) ν).comap id (measurable_id'' aeSMulInvariants_le)

variable (ν : Measure X) [IsFiniteMeasure ν]

/-- The ergodic component of a flow at `x` is the component at `x` of the corresponding action of
`Multiplicative ℝ`. This unfolds the definition and is not a simp lemma, since the results on the
components are stated for `componentKernel`. -/
theorem componentKernel_apply (x : X) :
    componentKernel ϕ ν x = @actionComponentKernel (Multiplicative ℝ) X _ _
      (@Multiplicative.smul ℝ X ϕ.toAddAction.toVAdd) ν _ x := by
  rw [componentKernel, Kernel.comap_apply, id_eq]

/-- The ergodic components are probability measures. -/
instance isMarkovKernel_componentKernel : IsMarkovKernel (componentKernel ϕ ν) := by
  unfold componentKernel
  infer_instance

/-- The average of the ergodic components of `ν` is `ν`. -/
@[simp]
theorem componentKernel_comp : componentKernel ϕ ν ∘ₘ ν = ν := by
  let : AddAction ℝ X := ϕ.toAddAction
  rw [componentKernel]
  exact Probability.comap_condExpKernel_comp aeSMulInvariants_le

variable [BorelSpace X] [HasOuterApproxClosed X] {ϕ} {ν : ProbabilityMeasure X}

/-- Almost every component of a flow-invariant probability is ergodic for the flow. -/
theorem ae_ergodicVAdd_componentKernel (hν : ν ∈ flowInvariantProbabilities ϕ) :
    ∀ᵐ x ∂(ν : Measure X),
      @ErgodicVAdd ℝ X ϕ.toAddAction.toVAdd _ (componentKernel ϕ (ν : Measure X) x) := by
  let : AddAction ℝ X := ϕ.toAddAction
  -- In the next two steps `g • x` is `ϕ (toAdd g) x` by definition of `Multiplicative` and
  -- `Flow.toAddAction`.
  have : ContinuousSMul (Multiplicative ℝ) X :=
    ⟨ϕ.cont'.comp (continuous_toAdd.prodMap continuous_id)⟩
  have : SMulInvariantMeasure (Multiplicative ℝ) X (ν : Measure X) := ⟨fun t _ hs ↦
    (mem_flowInvariantProbabilities.1 hν t.toAdd).measure_preimage hs.nullMeasurableSet⟩
  filter_upwards [ae_ergodicSMul_actionComponentKernel_of_continuousSMul (G := Multiplicative ℝ)
    (μ := (ν : Measure X))] with x hx
  rw [ergodicVAdd_iff_ergodicSMul_multiplicative, componentKernel_apply]
  exact hx

/-- Almost every component of a flow-invariant probability is invariant under every time map. -/
theorem ae_measurePreserving_componentKernel (hν : ν ∈ flowInvariantProbabilities ϕ) :
    ∀ᵐ x ∂(ν : Measure X), ∀ t : ℝ, MeasurePreserving (ϕ t)
      (componentKernel ϕ (ν : Measure X) x) (componentKernel ϕ (ν : Measure X) x) := by
  let : AddAction ℝ X := ϕ.toAddAction
  filter_upwards [ae_ergodicVAdd_componentKernel hν] with x hx t
  refine ⟨(ϕ.continuous_toFun t).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (ϕ.continuous_toFun t).measurable hs]
  -- `t +ᵥ x` is `ϕ t x` by definition of `Flow.toAddAction`.
  exact hx.measure_preimage_vadd t hs

end Flow
