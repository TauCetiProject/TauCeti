/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strong measurability on products

An a.e. strongly measurable function admits a representative whose pullback along the first
projection is strongly measurable for any σ-algebra containing the pullback σ-algebra.
Applying a jointly strongly measurable family of continuous linear maps to a.e. strongly
measurable data in the second coordinate gives an a.e. strongly measurable function on the
product. This supplies joint measurability for parameter-dependent operator integrals.
-/

public section

namespace MeasureTheory

/-- An a.e. strongly measurable function has a representative whose pullback along the
first projection is strongly measurable for any σ-algebra containing the pullback σ-algebra.
An almost sure norm bound persists for any auxiliary measure. -/
theorem AEStronglyMeasurable.exists_stronglyMeasurable_fst_of_comap_le
    {α β E : Type*} {m : MeasurableSpace α} {m' : MeasurableSpace (α × β)}
    [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace E] [Norm E]
    {μ : Measure α} {v : α → E} {C : ℝ}
    (hv : AEStronglyMeasurable[m] v μ) (ν : Measure β) (hm : m.comap Prod.fst ≤ m')
    (hb : ∀ᵐ x ∂μ, ‖v x‖ ≤ C) :
    ∃ w : α → E, v =ᵐ[μ] w ∧ StronglyMeasurable[m'] (fun z : α × β ↦ w z.1) ∧
      ∀ᵐ z ∂μ.prod ν, ‖w z.1‖ ≤ C := by
  obtain ⟨w, hw, he⟩ := hv
  refine ⟨w, he, hw.comp_measurable (Measurable.of_comap_le hm), ?_⟩
  refine Measure.quasiMeasurePreserving_fst.ae (p := fun x ↦ ‖w x‖ ≤ C) ?_
  filter_upwards [he, hb] with x hx h
  rwa [← hx]

variable {α β 𝕜 E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Applying a jointly strongly measurable family of continuous linear maps to a.e. strongly
measurable data in the second coordinate gives a jointly a.e. strongly measurable function. -/
theorem StronglyMeasurable.aestronglyMeasurable_prod_clm_apply
    {μ : Measure α} {ν : Measure β} {A : α → β → E →L[𝕜] F}
    (hA : StronglyMeasurable (Function.uncurry A)) {g : β → E}
    (hg : AEStronglyMeasurable g ν) :
    AEStronglyMeasurable (fun z : α × β ↦ A z.1 z.2 (g z.2)) (μ.prod ν) := by
  exact hg.comp_snd.clm_apply_of_forall fun x ↦
    (continuous_eval_const x).comp_aestronglyMeasurable hA.aestronglyMeasurable

end MeasureTheory
