/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Conditional expectations on conditioning events

On a conditioning event where an integrable function is already measurable for the conditioning
σ-algebra, its conditional expectation is the function itself
(`MeasureTheory.condExp_ae_eq_restrict_of_aestronglyMeasurable_indicator`).

On a finite measure space, integrating the conditional expectation of an event's
indicator over a conditioning event recovers the mass of their intersection.
Consequently, equal conditional probabilities give equal masses on conditioning events.
The tested events may be null measurable. These identities connect conditional
expectations to restricted laws.

The conditional probabilities of an event and of its complement add up to one. For an event of
finite measure, in an arbitrary measure space, and a function which is almost everywhere strongly
measurable for the conditioning σ-algebra and integrable on the event, the conditional expectation
of the function restricted to the event is its product with the conditional probability of the
event. For an event of finite measure and a conditioning σ-algebra on which the measure is
σ-finite, a pointwise bound on the product of the conditional probability of the event and the
squared norm of a function almost everywhere strongly measurable for the conditioning σ-algebra
integrates to a bound on the second moment of that function over the event.
If the bound is integrable, then the function is square integrable over the event.

In an arbitrary measure space, the conditional expectation of a function pasted from two integrable
functions along a conditioning event is pasted from their conditional expectations
(`MeasureTheory.condExp_piecewise`), and restricting an integrable function to a conditioning event
restricts the integral of the norm of its conditional expectation to this event
(`TauCeti.integral_norm_condExp_indicator`).
The conditional expectations of the restrictions of a function to two conditioning events, on each
of which it is integrable, agree on their intersection
(`MeasureTheory.indicator_condExp_indicator_ae_eq`).

## Provenance

The statement of `TauCeti.lintegral_indicator_sq_le_of_condExp_mul_le` is adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/MaximalInequality.lean` by Rémy Degenne, declaration of the
same name.
-/

public section

open MeasureTheory Set
open scoped ENNReal

/-- Let `A` be an event of `𝓖` such that the restriction of an integrable function `f` to `A` is
almost everywhere strongly `𝓖`-measurable. Then the conditional expectation of `f` given `𝓖` is
almost everywhere equal to `f` on `A`. -/
theorem MeasureTheory.condExp_ae_eq_restrict_of_aestronglyMeasurable_indicator {Ω E : Type*}
    {𝓖 mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hm : 𝓖 ≤ mΩ) [SigmaFinite (μ.trim hm)] {f : Ω → E} (hf : Integrable f μ)
    {A : Set Ω} (hA : MeasurableSet[𝓖] A) (hfA : AEStronglyMeasurable[𝓖] (A.indicator f) μ) :
    μ[f | 𝓖] =ᵐ[μ.restrict A] f := by
  rw [ae_eq_restrict_iff_indicator_ae_eq (hm _ hA)]
  exact (condExp_indicator hf hA).symm.trans
    (condExp_of_aestronglyMeasurable' hm hfA (hf.indicator (hm _ hA)))

namespace TauCeti

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Integrating a conditional probability over a conditioning event recovers the
measure of the intersection, even when the tested event is only null measurable. -/
theorem setIntegral_condExp_indicator_one (hm : m ≤ mΩ) {A s : Set Ω}
    (hA : NullMeasurableSet A μ) (hs : MeasurableSet[m] s) :
    ∫ ω in s, μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω ∂μ = μ.real (A ∩ s) := by
  rw [setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator₀ hA) hs,
    integral_indicator₀ (hA.mono Measure.restrict_le_self), setIntegral_const]
  simp only [smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply₀ (hA.mono Measure.restrict_le_self)]

/-- Equal conditional probabilities give equal masses after intersection with any
conditioning event. -/
theorem measure_inter_eq_of_condExp_indicator_ae_eq (hm : m ≤ mΩ) {A B s : Set Ω}
    (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    (h : μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
      μ[B.indicator (fun _ ↦ (1 : ℝ)) | m]) (hs : MeasurableSet[m] s) :
    μ (A ∩ s) = μ (B ∩ s) := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
  have heq := integral_congr_ae (ae_restrict_of_ae h (s := s))
  rwa [setIntegral_condExp_indicator_one hm hA hs,
    setIntegral_condExp_indicator_one hm hB hs] at heq

/-- The conditional probabilities of an event and of its complement add up to `1`. -/
theorem condExp_indicator_one_add_compl (hm : m ≤ mΩ) {A : Set Ω} (hA : NullMeasurableSet A μ) :
    ∀ᵐ ω ∂μ, μ[A.indicator (1 : Ω → ℝ) | m] ω + μ[Aᶜ.indicator (1 : Ω → ℝ) | m] ω = 1 := by
  have h := condExp_add (μ := μ) ((integrable_const (1 : ℝ)).indicator₀ hA)
    ((integrable_const (1 : ℝ)).indicator₀ hA.compl) m
  rw [indicator_self_add_compl, condExp_const hm] at h
  exact h.mono fun ω hω ↦ hω.symm

omit [IsFiniteMeasure μ] in
/-- For a null-measurable event `A` of finite measure, which need not belong to `m`, and a function
`ζ` which is almost everywhere strongly `m`-measurable and integrable on `A`, the conditional
expectation of `ζ` restricted to `A` is the product of `ζ` with the conditional probability of
`A`. -/
theorem _root_.MeasureTheory.NullMeasurableSet.condExp_indicator_of_aestronglyMeasurable
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {A : Set Ω}
    (hA : NullMeasurableSet A μ) (hμA : μ A ≠ ∞) {ζ : Ω → F} (hζ : AEStronglyMeasurable[m] ζ μ)
    (hζA : IntegrableOn ζ A μ) :
    μ[A.indicator ζ | m] =ᵐ[μ] fun ω ↦ μ[A.indicator (1 : Ω → ℝ) | m] ω • ζ ω := by
  have h_smul : A.indicator ζ = A.indicator (1 : Ω → ℝ) • ζ :=
    funext fun ω ↦ by simpa using indicator_smul_apply_left A (1 : Ω → ℝ) ζ ω
  rw [h_smul]
  exact condExp_smul_of_aestronglyMeasurable_right
    ((integrableOn_const hμA).integrable_indicator₀ hA) (h_smul ▸ hζA.integrable_indicator₀ hA) hζ

omit [IsFiniteMeasure μ] in
/-- The conditional expectation of a function pasted from `f` and `g` along an `m`-measurable set
is pasted from the conditional expectations of `f` and `g`. -/
theorem _root_.MeasureTheory.condExp_piecewise
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : Ω → E} {S : Set Ω} [∀ ω, Decidable (ω ∈ S)] (hf : Integrable f μ)
    (hg : Integrable g μ) (hS : MeasurableSet[m] S) :
    μ[S.piecewise f g | m] =ᵐ[μ] S.piecewise (μ[f | m]) (μ[g | m]) := by
  by_cases hm : m ≤ mΩ
  swap
  · simp only [condExp_of_not_le hm]
    exact ae_of_all _ fun ω ↦ by simp [Set.piecewise]
  simp only [← Set.indicator_add_compl_eq_piecewise]
  exact (condExp_add (hf.indicator (hm _ hS)) (hg.indicator (hm _ hS.compl)) m).trans
    ((condExp_indicator hf hS).add (condExp_indicator hg hS.compl))

omit [IsFiniteMeasure μ] in
/-- The conditional expectations of the restrictions of `f` to two `m`-measurable sets, on each of
which `f` is integrable, agree almost everywhere on the intersection of the sets. -/
theorem _root_.MeasureTheory.indicator_condExp_indicator_ae_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Ω → E} {s t : Set Ω} (hs : MeasurableSet[m] s) (ht : MeasurableSet[m] t)
    (hfs : IntegrableOn f s μ) (hft : IntegrableOn f t μ) :
    s.indicator (μ[t.indicator f | m]) =ᵐ[μ] t.indicator (μ[s.indicator f | m]) := by
  by_cases hm : m ≤ mΩ
  swap; · simp [condExp_of_not_le hm]
  refine (condExp_indicator (hft.integrable_indicator (hm _ ht)) hs).symm.trans ?_
  rw [indicator_indicator, inter_comm, ← indicator_indicator]
  exact condExp_indicator (hfs.integrable_indicator (hm _ hs)) ht

omit [IsFiniteMeasure μ] in
/-- The `L¹` norm of the conditional expectation of the restriction of `f` to an `m`-measurable
event is the integral over the event of the norm of the conditional expectation of `f`. -/
theorem integral_norm_condExp_indicator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hm : m ≤ mΩ) {f : Ω → E} (hf : Integrable f μ) {s : Set Ω}
    (hs : MeasurableSet[m] s) :
    ∫ ω, ‖μ[s.indicator f | m] ω‖ ∂μ = ∫ ω in s, ‖μ[f | m] ω‖ ∂μ := by
  rw [← integral_indicator (hm s hs)]
  refine integral_congr_ae ((condExp_indicator hf hs).mono fun ω hω ↦ ?_)
  simp only [hω, norm_indicator_eq_indicator_norm]

section SecondMoment

omit [IsFiniteMeasure μ]

variable {F : Type*} [SeminormedAddGroup F] {B : Set Ω} {ζ : Ω → F} {h : Ω → ℝ}

/-- If `ζ` is almost everywhere strongly `m`-measurable and `μ[1_B | m] ‖ζ‖² ≤ h` almost
everywhere, for a null-measurable event `B` of finite measure and a sub-σ-algebra `m` on which `μ`
is σ-finite, then the second moment of `ζ` over `B` is at most the integral of `h`. Integrability
of `h` is not required: the integrals are lower integrals. -/
theorem lintegral_indicator_sq_le_of_condExp_mul_le (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hB : NullMeasurableSet B μ) (hμB : μ B ≠ ∞) (hζ : AEStronglyMeasurable[m] ζ μ)
    (h_le : ∀ᵐ ω ∂μ, μ[B.indicator (1 : Ω → ℝ) | m] ω * ‖ζ ω‖ ^ 2 ≤ h ω) :
    ∫⁻ ω, ‖B.indicator ζ ω‖ₑ ^ 2 ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (h ω) ∂μ := by
  have h_ind : (fun ω ↦ ‖B.indicator ζ ω‖ₑ ^ 2) = B.indicator fun ω ↦ ‖ζ ω‖ₑ ^ 2 :=
    (indicator_comp_of_zero (g := fun x : F ↦ ‖x‖ₑ ^ 2) (by simp)).symm
  -- Replace `ζ` by a strongly `m`-measurable function.
  rw [h_ind, lintegral_indicator₀ hB,
    lintegral_congr_ae (ae_restrict_of_ae (hζ.ae_eq_mk.mono fun ω hω ↦ by rw [hω])),
    MeasureTheory.setLIntegral_eq_lintegral_ofReal_condExp_mul hm hB hμB
      (hζ.stronglyMeasurable_mk.eNorm.pow_const 2)]
  refine lintegral_mono_ae ?_
  filter_upwards [h_le, hζ.ae_eq_mk] with ω h1 h2
  rw [← h2, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul' (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h1

/-- If `ζ` is almost everywhere strongly `m`-measurable and `μ[1_B | m] ‖ζ‖² ≤ h` almost
everywhere, for a null-measurable event `B` of finite measure, a sub-σ-algebra `m` on which `μ`
is σ-finite and an integrable `h`, then `ζ` is square integrable over `B`. -/
theorem memLp_two_indicator_of_condExp_mul_le (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hB : NullMeasurableSet B μ) (hμB : μ B ≠ ∞) (hζ : AEStronglyMeasurable[m] ζ μ)
    (hh : Integrable h μ)
    (h_le : ∀ᵐ ω ∂μ, μ[B.indicator (1 : Ω → ℝ) | m] ω * ‖ζ ω‖ ^ 2 ≤ h ω) :
    MemLp (B.indicator ζ) 2 μ :=
  ((hζ.mono hm).indicator₀ hB).memLp_two_iff_lintegral_enorm_sq_lt_top.2
    ((lintegral_indicator_sq_le_of_condExp_mul_le hm hB hμB hζ h_le).trans_lt hh.lintegral_lt_top)

/-- If `ζ` is almost everywhere strongly `m`-measurable and `μ[1_B | m] ‖ζ‖² ≤ h` almost
everywhere, for a null-measurable event `B` of finite measure, a sub-σ-algebra `m` on which `μ`
is σ-finite and an integrable `h`, then the second moment of `ζ` over `B` is at most the integral
of `h`. -/
theorem integral_indicator_sq_le_of_condExp_mul_le (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hB : NullMeasurableSet B μ) (hμB : μ B ≠ ∞) (hζ : AEStronglyMeasurable[m] ζ μ)
    (hh : Integrable h μ)
    (h_le : ∀ᵐ ω ∂μ, μ[B.indicator (1 : Ω → ℝ) | m] ω * ‖ζ ω‖ ^ 2 ≤ h ω) :
    ∫ ω, ‖B.indicator ζ ω‖ ^ 2 ∂μ ≤ ∫ ω, h ω ∂μ := by
  have hh_nonneg : 0 ≤ᵐ[μ] h := by
    filter_upwards [h_le, condExp_nonneg (μ := μ) (m := m) (ae_of_all _
      (indicator_nonneg (s := B) fun ω _ ↦ zero_le_one (α := ℝ)))] with ω h1 h2
    exact (mul_nonneg h2 (sq_nonneg _)).trans h1
  rw [integral_norm_sq_eq_toReal_lintegral_enorm ((hζ.mono hm).indicator₀ hB),
    integral_eq_lintegral_of_nonneg_ae hh_nonneg hh.aestronglyMeasurable]
  exact ENNReal.toReal_mono hh.lintegral_lt_top.ne
    (lintegral_indicator_sq_le_of_condExp_mul_le hm hB hμB hζ h_le)

end SecondMoment

end TauCeti
