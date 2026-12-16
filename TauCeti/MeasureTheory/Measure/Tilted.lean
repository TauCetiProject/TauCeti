/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Kernel.WithDensity

import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Densities, masses, and parameter measurability of exponentially tilted measures

Mathlib's `MeasureTheory.Measure.tilted` sends a measure `μ` and a potential `f` to the normalized
measure `(∫ exp f ∂μ)⁻¹ • exp f • μ`. This file adds the facts used to identify tilted
members of concrete families of distributions.

* `MeasureTheory.Measure.map_tilted` transports a tilt by a statistic on the target through
  a measurable pushforward, and `MeasureTheory.Measure.tilted_smul_measure` says that rescaling
  the reference measure by a finite nonzero constant does not change the tilt. Together they
  compute images of tilts of Lebesgue measure under dilations.
* `MeasureTheory.Measure.tilted_eq_withDensity_of_isProbabilityMeasure`: a probability measure
  with density `c * exp f` is the tilt by `f`, which identifies a tilt with a named law given by
  its normalized density.
* `TauCeti.tilted_withDensity`: tilting a measure with density `g` multiplies `g` by the
  normalized weight, so a tilted law with a density again has an explicit density.
* `TauCeti.tilted_apply_eq_div`: the mass of a set under a tilted measure is the exponential
  moment restricted to the set over the full exponential moment.
* `TauCeti.abs_toReal_setLIntegral_exp_div_sub_le_tanh`: if `l ≤ f - g ≤ u` almost everywhere,
  the normalized exponential weights of `f` and `g` give every measurable set masses within
  `tanh ((u - l) / 4)`; for integrable weights these are the masses under the tilts.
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

/-- The mass of a set under a tilted measure is the exponential moment restricted to the set,
divided by the full exponential moment. -/
theorem tilted_apply_eq_div {μ : Measure α} [SFinite μ] {f : α → ℝ}
    (hf : Integrable (fun x ↦ exp (f x)) μ) (s : Set α) :
    μ.tilted f s =
      (∫⁻ x in s, ENNReal.ofReal (exp (f x)) ∂μ) / ∫⁻ x, ENNReal.ofReal (exp (f x)) ∂μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have hZ : 0 < ∫ x, exp (f x) ∂μ := integral_exp_pos hf
  rw [tilted_apply, ← ofReal_integral_eq_lintegral_ofReal hf
    (ae_of_all _ fun x ↦ (exp_pos _).le)]
  simp only [ENNReal.ofReal_div_of_pos hZ, ENNReal.div_eq_inv_mul]
  exact lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hZ).ne')

/-- The comparison `TauCeti.abs_div_add_sub_div_add_le_tanh` for weights in `ℝ≥0∞`, where a zero or
infinite total weight makes both proportions `0`. -/
private theorem abs_toReal_div_add_sub_div_add_le_tanh {a b c d : ℝ≥0∞} {l u : ℝ} (hlu : l ≤ u)
    (hc : ENNReal.ofReal (exp l) * a ≤ c ∧ c ≤ ENNReal.ofReal (exp u) * a)
    (hd : ENNReal.ofReal (exp l) * b ≤ d ∧ d ≤ ENNReal.ofReal (exp u) * b) :
    |(c / (c + d)).toReal - (a / (a + b)).toReal| ≤ tanh ((u - l) / 4) := by
  have h₀ : 0 ≤ tanh ((u - l) / 4) := tanh_nonneg_iff.2 (by linarith)
  have hl : ENNReal.ofReal (exp l) ≠ 0 := (ENNReal.ofReal_pos.2 (exp_pos l)).ne'
  -- A degenerate total weight `a + b` is one of `c + d`, and both proportions vanish.
  rcases eq_or_ne (a + b) 0 with hab | hab
  · obtain ⟨rfl, rfl⟩ := add_eq_zero.1 hab
    obtain rfl : c = 0 := nonpos_iff_eq_zero.1 (by simpa using hc.2)
    simpa using h₀
  rcases eq_or_ne (a + b) ∞ with habt | habt
  · have hcd : c + d = ∞ := by
      rcases ENNReal.add_eq_top.1 habt with rfl | rfl
      · exact ENNReal.add_eq_top.2 (.inl (top_le_iff.1 (by simpa [hl] using hc.1)))
      · exact ENNReal.add_eq_top.2 (.inr (top_le_iff.1 (by simpa [hl] using hd.1)))
    simpa [hcd, habt] using h₀
  -- Otherwise all four weights are finite, and the real comparison applies.
  obtain ⟨ha, hb⟩ := ENNReal.add_ne_top.1 habt
  have hreal {x y : ℝ≥0∞} (hy : y ≠ ∞)
      (hxy : ENNReal.ofReal (exp l) * y ≤ x ∧ x ≤ ENNReal.ofReal (exp u) * y) :
      x ≠ ∞ ∧ exp l * y.toReal ≤ x.toReal ∧ x.toReal ≤ exp u * y.toReal := by
    have hx : x ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy) hxy.2
    refine ⟨hx, ?_, ?_⟩
    · simpa [ENNReal.toReal_mul, (exp_pos _).le] using ENNReal.toReal_mono hx hxy.1
    · simpa [ENNReal.toReal_mul, (exp_pos _).le] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy) hxy.2
  obtain ⟨hct, hc'⟩ := hreal ha hc
  obtain ⟨hdt, hd'⟩ := hreal hb hd
  rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_add hct hdt,
    ENNReal.toReal_add ha hb]
  refine abs_div_add_sub_div_add_le_tanh ?_ hc' hd'
  rw [← ENNReal.toReal_add ha hb]
  exact ENNReal.toReal_pos hab habt

/-- **Exponential tilts under a bounded change of the potential.** If `l ≤ f - g ≤ u` almost
everywhere, the normalized exponential weights of `f` and `g` give every null-measurable set masses
that differ by at most `tanh ((u - l) / 4)`. The masses are written as ratios of lower integrals,
which for an integrable `exp f` are the masses under `μ.tilted f`
(`TauCeti.tilted_apply_eq_div`); no measurability or integrability is needed, since a degenerate
total weight of `f` (zero or infinite) forces the same for `g`, and both ratios vanish. -/
theorem abs_toReal_setLIntegral_exp_div_sub_le_tanh {μ : Measure α} {f g : α → ℝ} {l u : ℝ}
    (hlu : l ≤ u) (h : ∀ᵐ x ∂μ, l ≤ f x - g x ∧ f x - g x ≤ u) {s : Set α}
    (hs : NullMeasurableSet s μ) :
    |((∫⁻ x in s, ENNReal.ofReal (exp (f x)) ∂μ) /
          ∫⁻ x, ENNReal.ofReal (exp (f x)) ∂μ).toReal -
        ((∫⁻ x in s, ENNReal.ofReal (exp (g x)) ∂μ) /
          ∫⁻ x, ENNReal.ofReal (exp (g x)) ∂μ).toReal| ≤ tanh ((u - l) / 4) := by
  -- Under any measure on which `l ≤ f - g ≤ u` a.e., the weight of `f` is between `exp l` and
  -- `exp u` times the weight of `g`.
  have hcmp (ν : Measure α) (hν : ∀ᵐ x ∂ν, l ≤ f x - g x ∧ f x - g x ≤ u) :
      ENNReal.ofReal (exp l) * ∫⁻ x, ENNReal.ofReal (exp (g x)) ∂ν ≤
          ∫⁻ x, ENNReal.ofReal (exp (f x)) ∂ν ∧
        ∫⁻ x, ENNReal.ofReal (exp (f x)) ∂ν ≤
          ENNReal.ofReal (exp u) * ∫⁻ x, ENNReal.ofReal (exp (g x)) ∂ν := by
    simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    constructor <;> refine lintegral_mono_ae (hν.mono fun x hx ↦ ?_) <;>
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add] <;>
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by linarith [hx.1, hx.2]))
  -- Split the total weights over `s` and its complement.
  rw [← lintegral_add_compl₀ (μ := μ) (fun x ↦ ENNReal.ofReal (exp (f x))) hs,
    ← lintegral_add_compl₀ (μ := μ) (fun x ↦ ENNReal.ofReal (exp (g x))) hs]
  exact abs_toReal_div_add_sub_div_add_le_tanh hlu (hcmp _ (ae_restrict_of_ae h))
    (hcmp _ (ae_restrict_of_ae h))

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
product of the normalized exponential weights with respect to the original product measure. No
measurability of the potentials is needed: if one of them is not almost-everywhere measurable,
both sides are the zero measure. -/
theorem pi_tilted_eq_withDensity {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, α i → ℝ) :
    Measure.pi (fun i ↦ (μ i).tilted (f i)) = (Measure.pi μ).withDensity
      (fun x ↦ ∏ i, ENNReal.ofReal (exp (f i (x i)) / ∫ y, exp (f i y) ∂μ i)) := by
  by_cases hf : ∀ i, AEMeasurable (f i) (μ i)
  · simp only [Measure.tilted]
    exact TauCeti.pi_withDensity₀ μ fun i ↦ by fun_prop
  -- Otherwise one factor is the zero measure and its normalized weight vanishes identically.
  push Not at hf
  obtain ⟨i, hi⟩ := hf
  have hZ : ∫ y, exp (f i y) ∂μ i = 0 :=
    integral_undef fun h ↦ hi (aemeasurable_of_aemeasurable_exp h.1.aemeasurable)
  have h0 : Measure.pi (fun j ↦ (μ j).tilted (f j)) = 0 := by
    rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [tilted_of_not_aemeasurable hi])
  have hw : (fun x : ∀ j, α j ↦ ∏ j, ENNReal.ofReal (exp (f j (x j)) / ∫ y, exp (f j y) ∂μ j)) =
      0 :=
    funext fun x ↦ Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hZ])
  rw [h0, hw, withDensity_zero]

end TauCeti

namespace MeasureTheory.Measure

/-- Pushing an exponential tilt forward commutes with tilting by a statistic on the target. -/
theorem map_tilted {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} {g : β → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (μ.tilted (g ∘ f)).map f = (μ.map f).tilted g := by
  rw [Measure.tilted, Measure.tilted, integral_map hf.aemeasurable
    (hg.exp.stronglyMeasurable.aestronglyMeasurable)]
  exact map_withDensity_comp hf.aemeasurable ((hg.exp.div_const _).ennreal_ofReal).aemeasurable

/-- Tilting is insensitive to rescaling the reference measure by a finite nonzero constant: the
normalization absorbs the constant. -/
@[simp]
theorem tilted_smul_measure {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) : (c • μ).tilted f = μ.tilted f := by
  rw [Measure.tilted, Measure.tilted, integral_smul_measure, withDensity_smul_measure,
    ← withDensity_smul' _ _ hc]
  congr 1
  funext x
  -- The factor `c` in front cancels the factor `c.toReal` in the normalization.
  have hcancel : c.toReal * (exp (f x) / (c.toReal * ∫ x, exp (f x) ∂μ)) =
      exp (f x) / ∫ x, exp (f x) ∂μ := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ (ENNReal.toReal_ne_zero.mpr ⟨hc0, hc⟩)]
  rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← hcancel, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hc]

/-- A probability measure with density `c * exp (f x)` with respect to `μ` is the tilt of `μ` by
`f`: the normalizing constant `∫ exp f ∂μ` of the tilt is forced to be `c⁻¹`. -/
theorem tilted_eq_withDensity_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEMeasurable f μ) {c : ℝ}
    [IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (c * exp (f x)))] :
    μ.tilted f = μ.withDensity fun x ↦ ENNReal.ofReal (c * exp (f x)) := by
  have hmass : ∫⁻ x, ENNReal.ofReal (c * exp (f x)) ∂μ = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, measure_univ]
  have hc : 0 ≤ c := by
    by_contra! hc
    simp [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hc.le (exp_pos _).le)] at hmass
  -- The total mass `c * ∫ exp f ∂μ = 1` identifies the normalizing constant.
  have hZ : c * ∫ x, exp (f x) ∂μ = 1 := by
    rw [← integral_const_mul, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ by positivity) (by fun_prop), hmass, ENNReal.toReal_one]
  rw [Measure.tilted, eq_inv_of_mul_eq_one_right hZ]
  simp_rw [div_inv_eq_mul, mul_comm]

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
  rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
  simp [exp_neg, div_eq_mul_inv, mul_comm]

/-- A measure for which some exponential weight `exp ∘ f` is integrable is σ-finite. -/
theorem sigmaFinite_of_integrable_exp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable (fun x ↦ exp (f x)) μ) : SigmaFinite μ := by
  rw [← withDensity_tilted_exp_neg hf]
  infer_instance

end MeasureTheory.Measure
