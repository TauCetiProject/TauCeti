/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.ComponentKernel
public import TauCeti.Dynamics.Ergodic.Action.UniversalComponents
import TauCeti.Probability.Kernel.ConditionalExpectation

/-!
# Transporting components through a family of maps

A measurable map can take values in any countably generated measurable space.
If a selector recovers the image of each ergodic probability on a common
set of full measure, it recovers the image of almost every component.
-/

public section

open MeasureTheory Set Filter TauCeti ProbabilityTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

variable [TopologicalSpace X] [BorelSpace X] [HasOuterApproxClosed X]
  {G : Type*} [Group G] [TopologicalSpace G] [FirstCountableTopology G]
  [TopologicalSpace.SeparableSpace G] [MulAction G X] [ContinuousSMul G X]
  {μ : Measure X} [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]

variable (G) in
/-- A component selector valid on the image recovers the images of
the original components. -/
theorem ae_map_actionComponentKernel
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    {F : Y → Measure Y} (hF : Measurable F)
    {f : X → Y} (hf : Measurable f) {S : Set Y}
    (hs : ∀ᵐ x ∂μ, f x ∈ S)
    (hsel : ∀ η : Measure X, IsProbabilityMeasure η → ErgodicSMul G X η →
      (∀ᵐ x ∂η, f x ∈ S) → ∀ᵐ x ∂η, F (f x) = η.map f) :
    ∀ᵐ x ∂μ, F (f x) = (actionComponentKernel G μ x).map f := by
  have he : ∀ᵐ x ∂μ, ∀ᵐ y ∂actionComponentKernel G μ x,
      F (f y) = (actionComponentKernel G μ x).map f := by
    filter_upwards [Probability.ae_ae_condExpKernel (aeSMulInvariants_le (M := G)) hs,
      ae_ergodicSMul_actionComponentKernel_of_continuousSMul (G := G) (μ := μ)]
      with x hx hx'
    exact hsel _ inferInstance hx' hx
  have ht (A : MeasureTheory.ProbabilityMeasureCodeIndex Y) : ∀ᵐ x ∂μ,
      F (f x) A.val = (actionComponentKernel G μ x).map f A.val := by
    have hm := MeasureTheory.measurableSet_probabilityMeasureCodeIndex A
    have hm' := Kernel.measurable_coe (actionComponentKernel G μ) (hf hm)
    simp only [Measure.map_apply hf hm]
    apply hm'.ae_of_ae_condExpKernel (p := fun x v ↦ F (f x) A.val = v) aeSMulInvariants_le
      (measurableSet_eq_fun ((Measure.measurable_coe hm).comp (hF.comp hf))
        (hm'.mono aeSMulInvariants_le le_rfl))
    filter_upwards [he] with x hx
    filter_upwards [hx] with y hy
    rw [hy, Measure.map_apply hf hm]
  filter_upwards [ae_all_iff.mpr ht] with x hx
  have : IsProbabilityMeasure ((actionComponentKernel G μ x).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  exact (Measure.ext_of_probabilityMeasureCodeIndex fun i ↦ (hx i).symm).symm

end TauCeti
