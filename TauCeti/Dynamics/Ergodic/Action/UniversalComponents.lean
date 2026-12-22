/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Decomposition
import TauCeti.MeasureTheory.Group.ErgodicExtreme
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding
import TauCeti.Probability.Kernel.ConditionalExpectation

/-!
# A common domain for the ergodic component map

`TauCeti.exists_conull_forall_ergodicSMul_ae_actionComponentKernel_eq` gives one
`μ`-conull set `Q` for a countable monoid action on a standard Borel space with
finite invariant measure `μ`. For every ergodic probability `η` carried by `Q`,
`actionComponentKernel D μ x = η` for `η`-almost every `x`. This also holds when
`η` is singular to `μ`.

This common set lets us identify the component measure after transport by a
measurable map. We can check that the image probability is ergodic and gives
full mass to `Q` without choosing a new exceptional set for each probability.
-/

public section

open MeasureTheory Set Filter ProbabilityTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

variable (D : Type*) [Monoid D] [Countable D] [MulAction D X] [MeasurableConstSMul D X]
  (μ : Measure X) [IsFiniteMeasure μ] [SMulInvariantMeasure D X μ]

private theorem exists_conull_component_test {A : Set X} (ha : MeasurableSet A) :
    ∃ Q : Set X, (∀ᵐ x ∂μ, x ∈ Q) ∧
      ∀ η : Measure X, IsProbabilityMeasure η → ErgodicSMul D X η →
        (∀ᵐ x ∂η, x ∈ Q) → ∀ᵐ x ∂η, (actionComponentKernel D μ x) A = η A := by
  obtain ⟨f, S, hf, hs, htest⟩ :=
    ha.exists_measurable_aeSMulInvariants_measureReal_eq (G := D) (measure_ne_top μ A)
  have hl := aeSMulInvariants_le (M := D) (μ := μ)
  have hm := hf.mono hl le_rfl
  have he := (aestronglyMeasurable_aeSMulInvariants_iff hm.aestronglyMeasurable
    (fun d : D ↦ (measurePreserving_smul d μ).quasiMeasurePreserving)).mp
      (hf.stronglyMeasurable.aestronglyMeasurable)
  let Q := {x | x ∈ S ∧ (∀ d : D, f (d • x) = f x) ∧
    (actionComponentKernel D μ x).real A = f x}
  refine ⟨Q, ?_, ?_⟩
  · filter_upwards [hs, ae_all_iff.mpr he, Probability.ae_ae_condExpKernel hl hs,
      Probability.ae_ae_eq_condExpKernel_of_measurable (μ := μ) hl hf,
      ae_smulInvariantMeasure_actionComponentKernel (M := D) (μ := μ)]
      with x hx h1 h2 h3 h4
    exact ⟨hx, h1, htest _ inferInstance h4 h2 _ h3⟩
  intro η hη her hq
  obtain ⟨a, heq⟩ := ErgodicSMul.ae_eq_const_of_forall_ae_eq_comp_smul₀ D
    (μ := η) hm.nullMeasurable (fun d ↦ hq.mono fun x hx ↦ hx.2.1 d)
  have hv := htest η hη her.toSMulInvariantMeasure (hq.mono fun _ h ↦ h.1) a heq
  filter_upwards [hq, heq] with x hx h
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact hx.2.2.trans (h.trans hv.symm)

/-- There is a `μ`-conull set `Q` such that every ergodic invariant probability `η`
with `η`-almost every point in `Q` satisfies `actionComponentKernel D μ x = η`
for `η`-almost every `x`, even if `η` is singular with respect to `μ`. -/
theorem exists_conull_forall_ergodicSMul_ae_actionComponentKernel_eq :
    ∃ Q : Set X, (∀ᵐ x ∂μ, x ∈ Q) ∧
      ∀ η : Measure X, IsProbabilityMeasure η → ErgodicSMul D X η →
        (∀ᵐ x ∂η, x ∈ Q) → ∀ᵐ x ∂η, actionComponentKernel D μ x = η := by
  choose Q hQ ht using fun A : MeasureTheory.ProbabilityMeasureCodeIndex X ↦
    exists_conull_component_test D μ (MeasureTheory.measurableSet_probabilityMeasureCodeIndex A)
  refine ⟨⋂ A, Q A, ?_, ?_⟩
  · exact (ae_all_iff.mpr hQ).mono fun _ h ↦ mem_iInter.mpr h
  intro η hη her h
  filter_upwards [ae_all_iff.mpr fun A ↦ ht A η hη her
    (h.mono fun _ hx ↦ mem_iInter.mp hx A)] with x hx
  exact Measure.ext_of_probabilityMeasureCodeIndex hx

end TauCeti
