/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Integrating conditional probabilities

On a finite measure space, integrating the conditional expectation of an event's
indicator over a conditioning event recovers the mass of their intersection.
Consequently, equal conditional probabilities give equal masses on conditioning events.
The tested events may be null measurable. These identities connect conditional
expectations to restricted laws.

The conditional probabilities of an event and of its complement add up to one. The conditional
expectation of a function measurable for the conditioning σ-algebra, restricted to an event, is its
product with the conditional probability of the event. Hence a pointwise bound on the product of
the conditional probability of an event and the squared norm of such a function integrates to a
bound on the second moment of that function over the event.

## Provenance

The statement of `TauCeti.lintegral_indicator_sq_le_of_condExp_mul_le` is adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/MaximalInequality.lean` by Rémy Degenne, declaration of the
same name.
-/

public section

open MeasureTheory Set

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
theorem condExp_indicator_one_add_compl (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, μ[A.indicator (1 : Ω → ℝ) | m] ω + μ[Aᶜ.indicator (1 : Ω → ℝ) | m] ω = 1 := by
  have h := condExp_add (μ := μ) ((integrable_const (1 : ℝ)).indicator hA)
    ((integrable_const (1 : ℝ)).indicator hA.compl) m
  rw [indicator_self_add_compl, condExp_const hm] at h
  exact h.mono fun ω hω ↦ hω.symm

/-- The conditional expectation of an `m`-measurable function restricted to an event `A`, which
need not belong to `m`, is its product with the conditional probability of `A`. -/
theorem condExp_indicator_of_stronglyMeasurable {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {A : Set Ω} (hA : MeasurableSet A) {ζ : Ω → F}
    (hζ : StronglyMeasurable[m] ζ) (hζA : IntegrableOn ζ A μ) :
    μ[A.indicator ζ | m] =ᵐ[μ] fun ω ↦ μ[A.indicator (1 : Ω → ℝ) | m] ω • ζ ω := by
  have h_smul : A.indicator ζ = A.indicator (1 : Ω → ℝ) • ζ := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [h_smul]
  exact condExp_smul_of_aestronglyMeasurable_right ((integrable_const (1 : ℝ)).indicator hA)
    (h_smul ▸ hζA.integrable_indicator hA) hζ.aestronglyMeasurable

/-- If `ζ` is `m`-measurable and `μ[1_B | m] ‖ζ‖² ≤ h` almost everywhere, then the second moment
of `ζ` over `B` is at most the integral of `h`. Integrability of `h` is not required: the integrals
are lower integrals. -/
theorem lintegral_indicator_sq_le_of_condExp_mul_le {F : Type*} [NormedAddCommGroup F]
    (hm : m ≤ mΩ) {B : Set Ω} (hB : MeasurableSet B) {ζ : Ω → F} (hζ : StronglyMeasurable[m] ζ)
    {h : Ω → ℝ} (h_le : ∀ᵐ ω ∂μ, μ[B.indicator (1 : Ω → ℝ) | m] ω * ‖ζ ω‖ ^ 2 ≤ h ω) :
    ∫⁻ ω, ‖B.indicator ζ ω‖ₑ ^ 2 ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (h ω) ∂μ := by
  have h_ind (ω : Ω) : ‖B.indicator ζ ω‖ₑ ^ 2 = B.indicator (fun ω ↦ ‖ζ ω‖ₑ ^ 2) ω := by
    by_cases hω : ω ∈ B <;> simp [hω]
  simp_rw [h_ind]
  rw [lintegral_indicator hB, MeasureTheory.setLIntegral_eq_lintegral_ofReal_condExp_mul hm hB
    (hζ.eNorm.pow_const 2)]
  refine lintegral_mono_ae (h_le.mono fun ω hω ↦ ?_)
  refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal hω)
  rw [ENNReal.ofReal_mul' (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end TauCeti
