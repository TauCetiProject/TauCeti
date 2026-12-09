/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Kernel.WithDensity

import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Densities, masses, and parameter measurability of exponentially tilted measures

Mathlib's `MeasureTheory.Measure.tilted` sends a measure `μ` and a potential `f` to the normalized
measure `(∫ exp f ∂μ)⁻¹ • exp f • μ`. This file adds the facts used to identify tilted
members of concrete families of distributions.

* `MeasureTheory.Measure.map_tilted` transports a tilt by a statistic on the target through
  a measurable pushforward.
* `TauCeti.tilted_withDensity`: tilting a measure with density `g` multiplies `g` by the
  normalized weight, so a tilted law with a density again has an explicit density.
* `TauCeti.tilted_singleton`: the mass of a singleton under a tilted measure, which identifies
  tilted laws on countable spaces; `TauCeti.tilted_dirac` records that point masses are fixed.
* `TauCeti.measurable_tilted` and `MeasureTheory.Measure.measurable_tilted`: a jointly measurable
  family of potentials tilts an s-finite kernel, or any fixed measure (s-finite or not), into a
  measurable family of measures for the Giry measurable structure.
* `MeasureTheory.Measure.withDensity_tilted_exp_neg`: a tilt is undone by the density
  `exp (-f x) * ∫ y, exp (f y) ∂μ`, so `μ` is recovered from `μ.tilted f`; in particular a measure
  with an integrable exponential weight is σ-finite
  (`MeasureTheory.Measure.sigmaFinite_of_integrable_exp`).
* `TauCeti.pi_tilted_eq_withDensity`: the product of tilted measures has the
  product of their normalized exponential weights as its density.
-/

public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal

namespace TauCeti

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- Tilting a measure with density `g` multiplies the density by the normalized exponential
weight. -/
theorem tilted_withDensity {μ : Measure α} {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) {f : α → ℝ}
    (hf : AEMeasurable f μ) :
    (μ.withDensity g).tilted f = μ.withDensity
      (fun x ↦ g x * ENNReal.ofReal (exp (f x) / ∫ y, exp (f y) ∂μ.withDensity g)) := by
  rw [Measure.tilted, ← withDensity_mul₀ hg (by fun_prop), Pi.mul_def]

/-- The mass of a singleton under an exponentially tilted measure. -/
theorem tilted_singleton [MeasurableSingletonClass α] (μ : Measure α) (f : α → ℝ) (a : α) :
    μ.tilted f {a} = ENNReal.ofReal (exp (f a) / ∫ x, exp (f x) ∂μ) * μ {a} := by
  rw [tilted_apply' _ _ (measurableSet_singleton a), lintegral_singleton]

/-- A point mass is unchanged by every tilt. -/
@[simp]
theorem tilted_dirac [MeasurableSingletonClass α] (a : α) (f : α → ℝ) :
    (Measure.dirac a).tilted f = Measure.dirac a := by
  rw [tilted_congr (ae_eq_dirac f)]
  exact tilted_const _ _

/-- **Parameter measurability of tilting.** Tilting the members of an s-finite kernel by a
jointly measurable family of potentials gives a measurable family of measures. -/
theorem measurable_tilted (κ : Kernel β α) [IsSFiniteKernel κ] {f : β → α → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun b ↦ (κ b).tilted (f b) := by
  have hZ : Measurable fun b ↦ ∫ x, exp (f b x) ∂κ b :=
    (measurable_exp.comp hf).stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hw : Measurable (Function.uncurry fun b x ↦
      ENNReal.ofReal (exp (f b x) / ∫ y, exp (f b y) ∂κ b)) :=
    ((measurable_exp.comp hf).div (hZ.comp measurable_fst)).ennreal_ofReal
  have h : (fun b ↦ (κ b).tilted (f b)) = Kernel.withDensity κ fun b x ↦
      ENNReal.ofReal (exp (f b x) / ∫ y, exp (f b y) ∂κ b) := by
    funext b
    rw [Kernel.withDensity_apply _ hw, Measure.tilted]
  rw [h]
  exact (Kernel.withDensity κ _).measurable

/-- For an integrable exponential weight `exp ∘ f`, an observable with values in a real normed
space has vanishing Bochner integral under the tilted measure `μ.tilted f` iff its product with
the weight has vanishing Bochner integral under `μ`. -/
theorem integral_tilted_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable (fun x ↦ exp (f x)) μ) {g : α → E} :
    ∫ x, g x ∂μ.tilted f = 0 ↔ ∫ x, exp (f x) • g x ∂μ = 0 := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  simp_rw [integral_tilted, div_eq_inv_mul, mul_smul, integral_smul, smul_eq_zero, inv_eq_zero,
    or_iff_right (integral_exp_pos hf).ne']

/-- A finite product of exponentially tilted σ-finite measures has density equal to the
product of the normalized exponential weights with respect to the original product measure. -/
theorem pi_tilted_eq_withDensity {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ} (hf : ∀ i, AEMeasurable (f i) (μ i)) :
    Measure.pi (fun i ↦ (μ i).tilted (f i)) = (Measure.pi μ).withDensity
      (fun x ↦ ∏ i, ENNReal.ofReal (exp (f i (x i)) / ∫ y, exp (f i y) ∂μ i)) := by
  simp only [Measure.tilted]
  exact TauCeti.pi_withDensity₀ μ fun i ↦ by fun_prop

end TauCeti

namespace MeasureTheory.Measure

/-- Pushing an exponential tilt forward commutes with tilting by a statistic on the target. -/
theorem map_tilted {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} {g : β → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (μ.tilted (g ∘ f)).map f = (μ.map f).tilted g := by
  rw [Measure.tilted, Measure.tilted, integral_map hf.aemeasurable
    (hg.exp.stronglyMeasurable.aestronglyMeasurable)]
  exact map_withDensity_comp hf.aemeasurable ((hg.exp.div_const _).ennreal_ofReal).aemeasurable

/-- **Parameter measurability of tilting a fixed measure.** Tilting a measure by a jointly
measurable family of potentials gives a measurable family of measures. No s-finiteness is needed:
when `μ` is not s-finite, no `exp (f b ·)` is `μ`-integrable and every tilt is zero. -/
theorem measurable_tilted {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : β → α → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun b ↦ μ.tilted (f b) := by
  by_cases hμ : SFinite μ
  · exact TauCeti.measurable_tilted (ProbabilityTheory.Kernel.const β μ) hf
  · have h0 (b : β) : μ.tilted (f b) = 0 := tilted_of_not_integrable fun hint ↦
      hμ (sfinite_of_absolutelyContinuous (absolutelyContinuous_tilted hint))
    simpa only [h0] using measurable_const

/-- **A tilt is undone by the reciprocal weight.** If `exp ∘ f` is `μ`-integrable, weighting the
tilted measure `μ.tilted f` by `exp (-f x) * ∫ y, exp (f y) ∂μ` gives back `μ`. -/
theorem withDensity_tilted_exp_neg {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable (fun x ↦ exp (f x)) μ) :
    (μ.tilted f).withDensity (fun x ↦ ENNReal.ofReal (exp (-f x) * ∫ y, exp (f y) ∂μ)) = μ := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  have hZ := integral_exp_pos hf
  have hfm : AEMeasurable f μ := aemeasurable_of_aemeasurable_exp hf.1.aemeasurable
  rw [Measure.tilted]
  convert withDensity_inv_same₀ (μ := μ)
    (f := fun x ↦ ENNReal.ofReal (exp (f x) / ∫ y, exp (f y) ∂μ))
    (by fun_prop) (by filter_upwards with x using by positivity)
    (by filter_upwards with x using ENNReal.ofReal_ne_top) using 2
  funext x
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_div', ← exp_neg,
    div_eq_mul_inv, inv_inv]

/-- A measure for which some exponential weight `exp ∘ f` is integrable is σ-finite. -/
theorem sigmaFinite_of_integrable_exp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable (fun x ↦ exp (f x)) μ) : SigmaFinite μ := by
  rw [← withDensity_tilted_exp_neg hf]
  infer_instance

end MeasureTheory.Measure
