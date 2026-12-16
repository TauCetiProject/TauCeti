/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import TauCeti.Dynamics.Ergodic.Action.AEInvariants
public import TauCeti.Probability.Kernel.Invariant
import TauCeti.MeasureTheory.Group.TranslationStabilizer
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
* `Measurable.ae_of_ae_actionComponentKernel` transfers a property with a parameter
  measurable for the invariant σ-algebra from the component laws to `μ`.
* `TauCeti.eq_of_ae_ergodicSMul_actionComponentKernel` identifies a probability
  from uniqueness for its ergodic components.
* `TauCeti.ae_forall_map_smul_actionComponentKernel`,
  `TauCeti.ae_smulInvariantMeasure_actionComponentKernel`: for a countable measurable action
  preserving `μ`, almost every component is invariant.
* `TauCeti.ae_smulInvariantMeasure_actionComponentKernel_of_le`: suppose that a separable,
  first-countable space `S` acts continuously and preserves `μ`. If every almost invariant
  event for `M` is almost invariant for `S`, almost every `M`-component is `S`-invariant.
* `TauCeti.ae_eq_actionComponentKernel_of_indicator`: almost everywhere uniqueness.
* `ErgodicSMul.ae_actionComponentKernel_eq`: for an ergodic probability, almost every component
  is `μ`.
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
    μ s = ∫⁻ x, actionComponentKernel M μ x s ∂μ :=
  Probability.measure_eq_lintegral_condExpKernel (aeSMulInvariants_le (M := M) (μ := μ)) hs

/-- The integral of an integrable observable is the average of its component integrals. -/
theorem integral_eq_integral_actionComponentKernel {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : X → F} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ x, ∫ y, f y ∂actionComponentKernel M μ x ∂μ :=
  Probability.integral_eq_integral_condExpKernel (aeSMulInvariants_le (M := M) (μ := μ)) hf

/-- **The component is tied to its point.** For every set `A` of the invariant σ-algebra,
`μ_x(A) = 1_A(x)` for almost every `x`. -/
theorem ae_actionComponentKernel_apply_eq_indicator {A : Set X}
    (hA : MeasurableSet[aeSMulInvariants M μ] A) :
    ∀ᵐ x ∂μ, actionComponentKernel M μ x A = A.indicator 1 x :=
  Probability.ae_condExpKernel_apply_eq_indicator (aeSMulInvariants_le (M := M) (μ := μ)) hA

/-- Suppose `f` is measurable for the invariant σ-algebra and its target has measurable
equality. Assume that the event `{x | p x (f x)}` is measurable. If `p y (f x)` holds
for almost every `y` in almost every component at `x`, then `p x (f x)` holds almost
everywhere under the original measure. -/
theorem _root_.Measurable.ae_of_ae_actionComponentKernel
    {Y : Type*} [MeasurableSpace Y] [MeasurableEq Y] {f : X → Y} {p : X → Y → Prop}
    (hf : Measurable[aeSMulInvariants M μ] f) (hp : MeasurableSet {x | p x (f x)})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂actionComponentKernel M μ x, p y (f x)) :
    ∀ᵐ x ∂μ, p x (f x) :=
  hf.ae_of_ae_condExpKernel (p := p) aeSMulInvariants_le hp h

/-- Suppose almost every component of a probability is ergodic. If a property holds
almost everywhere and determines each ergodic probability, it determines the original
probability. -/
theorem eq_of_ae_ergodicSMul_actionComponentKernel (G : Type*) [SMul G X]
    {μ ν : Measure X} [IsProbabilityMeasure ν]
    (he : ∀ᵐ x ∂ν, ErgodicSMul G X (actionComponentKernel G ν x))
    {P : X → Prop} (h : ∀ᵐ x ∂ν, P x) (hu : ∀ η : Measure X, IsProbabilityMeasure η →
      ErgodicSMul G X η → (∀ᵐ x ∂η, P x) → η = μ) :
    ν = μ := by
  have heq : ∀ᵐ x ∂ν, actionComponentKernel G ν x = μ := by
    filter_upwards [Probability.ae_ae_condExpKernel (aeSMulInvariants_le (M := G)) h, he]
      with x hx her
    exact hu _ inferInstance her hx
  ext s hs
  rw [measure_eq_lintegral_actionComponentKernel (M := G) hs]
  apply lintegral_eq_const
  exact heq.mono fun x hx ↦ congrArg (· s) hx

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
theorem _root_.ErgodicSMul.ae_actionComponentKernel_eq {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : ErgodicSMul M X μ) : ∀ᵐ x ∂μ, actionComponentKernel M μ x = μ := by
  have := hμ.toSMulInvariantMeasure
  have htriv (s : Set X) (hs : MeasurableSet[aeSMulInvariants M μ] s) : μ s = 0 ∨ μ s = 1 := by
    rcases eventuallyEmptyOrUniv_iff.1 (ergodicSMul_iff_aeSMulInvariants.1 hμ s hs) with h | h
    · exact .inr ((prob_compl_eq_zero_iff (measurableSet_aeSMulInvariants.1 hs).1).1
        (mem_ae_iff.1 h))
    · exact .inl (measure_eq_zero_iff_ae_notMem.2 h)
  exact Probability.ae_condExpKernel_eq_of_forall_zero_or_one
    (aeSMulInvariants_le (M := M) (μ := μ)) htriv

section

variable {S : Type*} [SMul S X] [SMulInvariantMeasure S X μ]
  [TopologicalSpace S] [FirstCountableTopology S] [TopologicalSpace.SeparableSpace S]
  [TopologicalSpace X] [BorelSpace X] [HasOuterApproxClosed X] [ContinuousSMul S X]

/-- If every almost invariant event for `M` is almost invariant for `S`, almost every
component for `M` is invariant under all of `S`. -/
theorem ae_smulInvariantMeasure_actionComponentKernel_of_le
    (h : aeSMulInvariants M μ ≤ aeSMulInvariants S μ) :
    ∀ᵐ x ∂μ, SMulInvariantMeasure S X (actionComponentKernel M μ x) := by
  obtain ⟨D, hc, hd⟩ := TopologicalSpace.exists_countable_dense S
  have := hc.to_subtype
  have hdense (d : D) : ∀ᵐ x ∂μ,
      (actionComponentKernel M μ x).map (d.val • ·) = actionComponentKernel M μ x :=
    Probability.map_condExpKernel_ae_eq_of_invariant (measurePreserving_smul d.val μ)
      fun _ hs ↦ (measurableSet_aeSMulInvariants.1 (h _ hs)).2 d.val
  filter_upwards [ae_all_iff.2 hdense] with x hx
  let ν := actionComponentKernel M μ x
  refine ⟨fun g s hs ↦ ?_⟩
  have hg : ν.map (g • ·) = ν :=
    hd.induction (P := fun k ↦ ν.map (k • ·) = ν) (fun k hk ↦ hx ⟨k, hk⟩)
      (Measure.isClosed_setOf_map_smul_eq_self ν) g
  rw [← Measure.map_apply (measurable_const_smul g) hs, hg]

end

variable [MeasurableConstSMul M X] [SMulInvariantMeasure M X μ]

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
