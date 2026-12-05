/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.AEInvariants
public import TauCeti.Probability.Kernel.Invariant
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
import TauCeti.Probability.Kernel.ConditionalExpectation

/-!
# The component kernel of a group action

For an action of `M` on a standard Borel space `X` with a finite measure `μ`, conditioning on the
invariant σ-algebra `TauCeti.aeSMulInvariants M μ` gives the component kernel
`TauCeti.actionComponentKernel M μ`, the conditional expectation kernel `x ↦ μ_x`. It is the
candidate for the ergodic decomposition of the action: its integral against `μ` is `μ`, it
computes the conditional expectation on the invariant σ-algebra, it ties each component to its
point through `μ_x(A) = 1_A(x)` for invariant `A`, its values are invariant for countable
measure-preserving actions, it is constant for ergodic `μ`, and it is unique almost everywhere
among probability-valued families with these conditional expectations.

## Main definitions

* `TauCeti.actionComponentKernel M μ`: the law of a point conditioned on the invariant
  σ-algebra of the action.

## Main results

* `TauCeti.condExp_aeSMulInvariants_ae_eq_integral_actionComponentKernel`: the integral
  identity `μ[f | aeSMulInvariants M μ] = ∫ f dμ_x` for integrable `f`.
* `TauCeti.actionComponentKernel_comp_trim`, `TauCeti.measure_eq_lintegral_actionComponentKernel`,
  `TauCeti.integral_eq_integral_actionComponentKernel`: averaging the components gives `μ`.
* `TauCeti.ae_actionComponentKernel_apply_eq_indicator`: `μ_x(A) = 1_A(x)` almost everywhere
  for every invariant set `A`.
* `TauCeti.ae_forall_map_smul_actionComponentKernel`,
  `TauCeti.ae_smulInvariantMeasure_actionComponentKernel`: for a countable measurable action
  preserving `μ`, almost every component is invariant.
* `TauCeti.ae_eq_actionComponentKernel_of_indicator`: almost everywhere uniqueness.
* `TauCeti.ae_actionComponentKernel_eq_of_ergodicSMul`: for an ergodic probability, almost every
  component is `μ`.
* `TauCeti.ae_actionComponentKernel_eq_dirac_of_forall_smul_eq`: for a trivial action, almost
  every component is the Dirac mass at its point.

## References

* G. A. Margulis, G. M. Tomanov, *Invariant measures for actions of unipotent groups over local
  fields on homogeneous spaces*, Invent. Math. 116 (1994), Definition 7.1 and Lemmas 7.2–7.3,
  pp. 370–372.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

namespace Probability

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- The conditional expectations of measurable indicators determine an almost surely
probability-valued family up to almost-everywhere equality with the conditional expectation
kernel. -/
theorem ae_eq_condExpKernel_of_indicator (hm : m ≤ mX) {ν : X → Measure X}
    (hν : ∀ᵐ x ∂μ, IsProbabilityMeasure (ν x))
    (h : ∀ s : Set X, MeasurableSet s →
      μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ] fun x ↦ (ν x).real s) :
    ∀ᵐ x ∂μ, ν x = condExpKernel μ m x := by
  classical
  let Q (x : X) : ProbabilityMeasure X := ⟨condExpKernel μ m x, inferInstance⟩
  let P (x : X) : ProbabilityMeasure X :=
    if hx : IsProbabilityMeasure (ν x) then ⟨ν x, hx⟩ else Q x
  have he : P =ᵐ[μ] Q := by
    apply ProbabilityMeasure.ae_eq_of_forall_apply_ae_eq
    intro s hs
    have hi : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const _).indicator hs
    filter_upwards [hν, h s hs, condExp_ae_eq_integral_condExpKernel hm hi] with x hprob hx hy
    have hm : (ν x) s = condExpKernel μ m x s :=
      (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1
        (hx.symm.trans (hy.trans (integral_indicator_one hs)))
    simpa [P, hprob, Q] using hm
  filter_upwards [hν, he] with x hprob hx
  simpa [P, hprob, Q] using congrArg (fun p : ProbabilityMeasure X ↦ (p : Measure X)) hx

omit [StandardBorelSpace X] in
/-- If every set of the sub-σ-algebra `m` is null or conull, the conditional expectation on `m`
of any function is almost everywhere its constant integral. -/
theorem condExp_ae_eq_integral_of_forall_eventuallyConst {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure X} [IsProbabilityMeasure μ] (hm : m ≤ mX)
    (htriv : ∀ s, MeasurableSet[m] s → μ s = 0 ∨ μ sᶜ = 0) (f : X → E) :
    μ[f | m] =ᵐ[μ] fun _ ↦ ∫ y, f y ∂μ := by
  by_cases hf : Integrable f μ
  case neg =>
    rw [condExp_of_not_integrable hf, integral_undef hf]
    rfl
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun _ _ _ ↦ integrableOn_const)
    (fun s hs _ ↦ ?_) stronglyMeasurable_const.aestronglyMeasurable).symm
  rcases htriv s hs with h0 | hfull
  · rw [setIntegral_measure_zero _ h0, setIntegral_measure_zero _ h0]
  · rw [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hfull), integral_const,
      probReal_univ, one_smul]

end Probability

variable {M X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [SMul M X]
  {μ : Measure X} [IsFiniteMeasure μ]

variable (M μ) in
/-- The law of a point conditioned on the invariant σ-algebra `aeSMulInvariants M μ` of an
action: the component kernel `x ↦ μ_x`. -/
noncomputable abbrev actionComponentKernel :
    @Kernel X X (aeSMulInvariants M μ) ‹MeasurableSpace X› :=
  condExpKernel μ (aeSMulInvariants M μ)

/-- **Integral identity.** For every integrable observable, the conditional expectation on the
invariant σ-algebra is its integral against the component law almost everywhere. -/
theorem condExp_aeSMulInvariants_ae_eq_integral_actionComponentKernel {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : X → F}
    (hf : Integrable f μ) :
    μ[f | aeSMulInvariants M μ] =ᵐ[μ] fun x ↦ ∫ y, f y ∂actionComponentKernel M μ x :=
  condExp_ae_eq_integral_condExpKernel (aeSMulInvariants_le (M := M) (μ := μ)) hf

variable (M μ) in
/-- Averaging the component laws reconstructs the measure. -/
theorem actionComponentKernel_comp_trim :
    actionComponentKernel M μ ∘ₘ μ.trim (aeSMulInvariants_le (M := M) (μ := μ)) = μ :=
  condExpKernel_comp_trim (aeSMulInvariants_le (M := M) (μ := μ))

/-- Each measurable event has measure equal to its average over the component laws. -/
theorem measure_eq_lintegral_actionComponentKernel {s : Set X} (hs : MeasurableSet s) :
    μ s = ∫⁻ x, actionComponentKernel M μ x s ∂μ := by
  have h := congrArg (fun ν : Measure X ↦ ν s) (actionComponentKernel_comp_trim M μ)
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_trim (aeSMulInvariants_le (M := M) (μ := μ)) (Kernel.measurable_coe _ hs)] at h
  exact h.symm

/-- The integral of an integrable observable is the average of its component integrals. -/
theorem integral_eq_integral_actionComponentKernel {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : X → F} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ x, ∫ y, f y ∂actionComponentKernel M μ x ∂μ := by
  rw [← integral_condExp (aeSMulInvariants_le (M := M) (μ := μ))]
  exact integral_congr_ae (condExp_aeSMulInvariants_ae_eq_integral_actionComponentKernel hf)

/-- **The component is tied to its point.** For every set `A` of the invariant σ-algebra,
`μ_x(A) = 1_A(x)` for almost every `x`. -/
theorem ae_actionComponentKernel_apply_eq_indicator {A : Set X}
    (hA : MeasurableSet[aeSMulInvariants M μ] A) :
    ∀ᵐ x ∂μ, actionComponentKernel M μ x A = A.indicator 1 x := by
  have hf : Measurable[aeSMulInvariants M μ] (A.indicator fun _ ↦ (1 : ℝ)) :=
    measurable_const.indicator hA
  filter_upwards [Probability.ae_ae_eq_condExpKernel_of_measurable
    (aeSMulInvariants_le (M := M) (μ := μ)) hf] with x hx
  by_cases hxA : x ∈ A
  · rw [indicator_of_mem hxA, Pi.one_apply,
      ← prob_compl_eq_zero_iff (measurableSet_aeSMulInvariants.1 hA).1,
      measure_eq_zero_iff_ae_notMem]
    filter_upwards [hx] with y hy hyA
    simp [indicator_of_mem hxA, indicator_of_notMem (notMem_of_mem_compl hyA)] at hy
  · rw [indicator_of_notMem hxA, measure_eq_zero_iff_ae_notMem]
    filter_upwards [hx] with y hy hyA
    simp [indicator_of_mem hyA, indicator_of_notMem hxA] at hy

/-- **Uniqueness.** The conditional expectations of measurable indicators on the invariant
σ-algebra determine an almost surely probability-valued family up to almost-everywhere equality
with the component kernel. -/
theorem ae_eq_actionComponentKernel_of_indicator {ν : X → Measure X}
    (hν : ∀ᵐ x ∂μ, IsProbabilityMeasure (ν x))
    (h : ∀ s : Set X, MeasurableSet s →
      μ[s.indicator (fun _ ↦ (1 : ℝ)) | aeSMulInvariants M μ] =ᵐ[μ] fun x ↦ (ν x).real s) :
    ∀ᵐ x ∂μ, ν x = actionComponentKernel M μ x :=
  Probability.ae_eq_condExpKernel_of_indicator (aeSMulInvariants_le (M := M) (μ := μ)) hν h

/-- **Trivial actions.** If every parameter acts as the identity, every measurable set is
invariant, and almost every component is the Dirac mass at its point. -/
theorem ae_actionComponentKernel_eq_dirac_of_forall_smul_eq (h : ∀ (c : M) (x : X), c • x = x) :
    ∀ᵐ x ∂μ, actionComponentKernel M μ x = Measure.dirac x := by
  refine (ae_eq_actionComponentKernel_of_indicator (.of_forall fun _ ↦ inferInstance)
    fun s hs ↦ ?_).mono fun _ hx ↦ hx.symm
  have hs' : MeasurableSet[aeSMulInvariants M μ] s :=
    measurableSet_aeSMulInvariants_of_preimage_eq hs fun c ↦ by ext x; simp [h]
  rw [condExp_of_stronglyMeasurable (aeSMulInvariants_le (M := M) (μ := μ))
    (stronglyMeasurable_const.indicator hs') ((integrable_const _).indicator hs)]
  refine .of_forall fun x ↦ ?_
  by_cases hx : x ∈ s <;> simp [measureReal_def, Measure.dirac_apply' _ hs, hx]

/-- **Ergodic measures are their own components.** For an ergodic invariant probability, almost
every component law is `μ`. -/
theorem ae_actionComponentKernel_eq_of_ergodicSMul {μ : Measure X} [IsProbabilityMeasure μ]
    [SMulInvariantMeasure M X μ] (hμ : ErgodicSMul M X μ) :
    ∀ᵐ x ∂μ, actionComponentKernel M μ x = μ := by
  have htriv (s : Set X) (hs : MeasurableSet[aeSMulInvariants M μ] s) : μ s = 0 ∨ μ sᶜ = 0 := by
    rcases eventuallyEmptyOrUniv_iff.1 (ergodicSMul_iff_aeSMulInvariants.1 hμ s hs) with h | h
    · exact .inr (mem_ae_iff.1 h)
    · exact .inl (measure_eq_zero_iff_ae_notMem.2 h)
  have h := ae_eq_actionComponentKernel_of_indicator (M := M) (μ := μ) (ν := fun _ ↦ μ)
    (.of_forall fun _ ↦ inferInstance) fun s hs ↦
      (Probability.condExp_ae_eq_integral_of_forall_eventuallyConst
        (aeSMulInvariants_le (M := M) (μ := μ)) htriv
        _).trans (.of_forall fun _ ↦ integral_indicator_one hs)
  exact h.mono fun _ hx ↦ hx.symm

variable [MeasurableSpace M] [MeasurableSMul M X] [SMulInvariantMeasure M X μ]

/-- **The components are invariant.** For a countable measurable action preserving `μ`, almost
every component law is preserved by every `m • ·`. -/
theorem ae_forall_map_smul_actionComponentKernel [Countable M] :
    ∀ᵐ x ∂μ, ∀ c : M, (actionComponentKernel M μ x).map (c • ·) = actionComponentKernel M μ x :=
  ae_all_iff.2 fun c ↦ Probability.map_condExpKernel_ae_eq_of_invariant
    (measurePreserving_smul c μ) fun _ hs ↦ (measurableSet_aeSMulInvariants.1 hs).2 c

/-- For a countable measurable action preserving `μ`, almost every component is an invariant
measure. -/
theorem ae_smulInvariantMeasure_actionComponentKernel [Countable M] :
    ∀ᵐ x ∂μ, SMulInvariantMeasure M X (actionComponentKernel M μ x) := by
  filter_upwards [ae_forall_map_smul_actionComponentKernel (M := M) (μ := μ)] with x hx
  refine ⟨fun c s hs ↦ ?_⟩
  rw [← Measure.map_apply (measurable_const_smul c) hs, hx c]

end TauCeti
