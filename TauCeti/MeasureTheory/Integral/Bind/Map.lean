/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Bind

/-!
# Bochner integration against mixtures of images of measures

Let `m = μ.bind fun a ↦ (ν a).map (T a)` be the mixture over `μ` of the images of measures `ν a`
under maps `T a`. An integral against `m` is the iterated integral
`∫ x, f x ∂m = ∫ a, ∫ c, f (T a c) ∂ν a ∂μ`. This file proves that formula for integrable `f`, with
the statements that make its right side meaningful: almost everywhere properties and integrability
pass to `f ∘ T a` for almost every `a`, and the inner integral is integrable.

These are the results of `TauCeti/MeasureTheory/Integral/Bind.lean` with the integrals against the
components pulled back along the maps `T a`.

## Main results

* `MeasureTheory.Measure.ae_ae_comp_of_ae_bind_map`: almost everywhere properties.
* `MeasureTheory.Measure.ae_integrable_comp_of_bind_map`,
  `MeasureTheory.Measure.integrable_integral_comp_of_bind_map`: integrability of the inner function
  and of its integral.
* `MeasureTheory.Measure.integral_bind_map`: the integral as an iterated integral.
-/

public section

namespace MeasureTheory.Measure

variable {α β γ E : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : α → Measure γ} {T : α → γ → β}

/-- A property that holds almost everywhere for the mixture of the images of `ν a` under `T a`
holds at `T a c` for almost every `a` and `ν a`-almost every `c`. -/
theorem ae_ae_comp_of_ae_bind_map (hK : AEMeasurable (fun a ↦ (ν a).map (T a)) μ)
    (hT : ∀ᵐ a ∂μ, AEMeasurable (T a) (ν a)) {p : β → Prop}
    (hp : ∀ᵐ x ∂μ.bind fun a ↦ (ν a).map (T a), p x) :
    ∀ᵐ a ∂μ, ∀ᵐ c ∂ν a, p (T a c) := by
  filter_upwards [ae_ae_of_ae_bind hK hp, hT] with a ha hTa
  exact ae_of_ae_map hTa ha

variable [NormedAddCommGroup E] {f : β → E}

/-- If `f` is integrable for the mixture of the images of `ν a` under `T a`, then `f ∘ T a` is
integrable for `ν a`, for almost every `a`. -/
theorem ae_integrable_comp_of_bind_map (hK : AEMeasurable (fun a ↦ (ν a).map (T a)) μ)
    (hT : ∀ᵐ a ∂μ, AEMeasurable (T a) (ν a))
    (hf : Integrable f (μ.bind fun a ↦ (ν a).map (T a))) :
    ∀ᵐ a ∂μ, Integrable (fun c ↦ f (T a c)) (ν a) := by
  filter_upwards [((integrable_bind_iff hK hf.aestronglyMeasurable).1 hf).1, hT] with a ha hTa
  exact ha.comp_aemeasurable hTa

variable [NormedSpace ℝ E]

private theorem ae_integral_map_eq_of_bind_map (hK : AEMeasurable (fun a ↦ (ν a).map (T a)) μ)
    (hT : ∀ᵐ a ∂μ, AEMeasurable (T a) (ν a))
    (hf : Integrable f (μ.bind fun a ↦ (ν a).map (T a))) :
    ∀ᵐ a ∂μ, ∫ x, f x ∂(ν a).map (T a) = ∫ c, f (T a c) ∂ν a := by
  filter_upwards [ae_aestronglyMeasurable_bind hK hf.aestronglyMeasurable, hT] with a ha hTa
  exact integral_map hTa ha

/-- If `f` is integrable for the mixture of the images of `ν a` under `T a`, then the integral of
`f ∘ T a` for `ν a` is an integrable function of `a`. -/
theorem integrable_integral_comp_of_bind_map
    (hK : AEMeasurable (fun a ↦ (ν a).map (T a)) μ) (hT : ∀ᵐ a ∂μ, AEMeasurable (T a) (ν a))
    (hf : Integrable f (μ.bind fun a ↦ (ν a).map (T a))) :
    Integrable (fun a ↦ ∫ c, f (T a c) ∂ν a) μ :=
  (integrable_congr (ae_integral_map_eq_of_bind_map hK hT hf)).1 (integrable_integral_bind hK hf)

/-- The integral of an integrable `f` against the mixture of the images of `ν a` under `T a` is the
iterated integral of `f (T a c)`. -/
theorem integral_bind_map (hK : AEMeasurable (fun a ↦ (ν a).map (T a)) μ)
    (hT : ∀ᵐ a ∂μ, AEMeasurable (T a) (ν a))
    (hf : Integrable f (μ.bind fun a ↦ (ν a).map (T a))) :
    ∫ x, f x ∂(μ.bind fun a ↦ (ν a).map (T a)) = ∫ a, ∫ c, f (T a c) ∂ν a ∂μ :=
  (integral_bind hK hf).trans (integral_congr_ae (ae_integral_map_eq_of_bind_map hK hT hf))

end MeasureTheory.Measure
