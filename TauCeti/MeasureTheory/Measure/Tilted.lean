/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Kernel.WithDensity

import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.MeasureTheory.Integral.Prod.Basic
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
* `MeasureTheory.Measure.tilted_add_const`: adding a constant to the potential does not change
  the tilt.
* `MeasureTheory.Measure.tilted_ne_zero_iff`: a tilt is nonzero exactly when the reference measure
  is nonzero and the exponential weight is integrable.
* `MeasureTheory.Measure.smul_le_and_le_smul_tilted`: tilting a finite measure by a function with
  values in `[a, b]` gives a measure comparable to it.
* `MeasureTheory.Measure.pi_tilted`: tilting each factor of a finite product measure is tilting
  the product by the sum of the coordinate potentials, so that a coordinatewise tilt of the
  single-site measures of a lattice field is a tilt of its product law.
  `MeasureTheory.Measure.prod_tilted` is the same statement for a product of two measures.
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
  `MeasureTheory.Measure.measureReal_tilted_singleton_le` bounds it by means of any other atom.
* `TauCeti.measurable_tilted` and `MeasureTheory.Measure.measurable_tilted`: a jointly measurable
  family of potentials tilts an s-finite kernel, or any fixed measure (s-finite or not), into a
  measurable family of measures for the Giry measurable structure.
* `MeasureTheory.Measure.withDensity_tilted_exp_neg`: a tilt is undone by the density
  `exp (-f x) * ∫ y, exp (f y) ∂μ`, so `μ` is recovered from `μ.tilted f`; in particular a measure
  with an integrable exponential weight is σ-finite
  (`MeasureTheory.Measure.sigmaFinite_of_integrable_exp`), and all tilts of a measure that is not
  σ-finite are zero (`MeasureTheory.Measure.tilted_of_not_sigmaFinite`).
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

/-- **Tilts of the factors of a finite product.** Tilting each factor `μ i` of a finite product
of σ-finite measures by `f i` is tilting the product measure by `x ↦ ∑ i, f i (x i)`. Neither
measurability nor integrability is needed: if some `exp ∘ f i` is not integrable, both sides are
zero.

Adapted from LML (https://github.com/anhhuyalex/LML at commit
f5adb9c714b7b0527d02aa8de8c77786ab12a332, Apache 2.0), file
`LeanMachineLearning/ForMathlib/Probability/Gibbs/ReplicaProduct.lean`
(`Measure.pi_tilted_eq_tilted_sum`). -/
theorem pi_tilted {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (f : ∀ i, α i → ℝ) :
    Measure.pi (fun i ↦ (μ i).tilted (f i)) = (Measure.pi μ).tilted fun x ↦ ∑ i, f i (x i) := by
  rw [TauCeti.pi_tilted_eq_withDensity, Measure.tilted]
  congr with x
  have hnorm : ∫ x, exp (∑ i, f i (x i)) ∂Measure.pi μ = ∏ i, ∫ y, exp (f i y) ∂μ i := by
    simp_rw [exp_sum]
    exact integral_fintype_prod_eq_prod (fun i y ↦ exp (f i y))
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      div_nonneg (exp_pos _).le (integral_nonneg fun _ ↦ (exp_pos _).le),
    Finset.prod_div_distrib, hnorm, exp_sum]

/-- **Tilts of the factors of a product.** Tilting `μ` by `f` and `ν` by `g` is tilting `μ.prod ν`
by `(x, y) ↦ f x + g y`. No measurability or integrability is needed: if `exp ∘ f` or `exp ∘ g` is
not integrable, both sides are zero. -/
theorem prod_tilted {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (ν : Measure β) [SFinite ν] (f : α → ℝ) (g : β → ℝ) :
    (μ.tilted f).prod (ν.tilted g) = (μ.prod ν).tilted fun z ↦ f z.1 + g z.2 := by
  by_cases h : AEMeasurable f μ ∧ AEMeasurable g ν
  · obtain ⟨hf, hg⟩ := h
    simp_rw [Measure.tilted]
    rw [prod_withDensity₀ (by fun_prop) (by fun_prop)]
    congr with z
    simp_rw [exp_add]
    rw [integral_prod_mul (fun x ↦ exp (f x)) (fun y ↦ exp (g y)),
      ← ENNReal.ofReal_mul (by positivity), div_mul_div_comm]
  -- Otherwise both sides vanish.
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  rcases eq_zero_or_neZero ν with rfl | _
  · simp
  have h0 : (μ.tilted f).prod (ν.tilted g) = 0 := by
    rcases not_and_or.1 h with hf | hg
    · rw [tilted_of_not_aemeasurable hf, Measure.zero_prod]
    · rw [tilted_of_not_aemeasurable hg, Measure.prod_zero]
  rw [h0, tilted_of_not_integrable fun hint ↦ h ?_]
  simp_rw [exp_add] at hint
  have hf := TauCeti.integrable_left_of_mul_prod_of_ae_ne_zero (f := fun x ↦ exp (f x))
    (g := fun y ↦ exp (g y)) hint (.of_forall fun _ ↦ exp_ne_zero _)
  have hg := TauCeti.integrable_left_of_mul_prod_of_ae_ne_zero (f := fun y ↦ exp (g y))
    (g := fun x ↦ exp (f x)) (hint.swap.congr (.of_forall fun _ ↦ mul_comm _ _))
    (.of_forall fun _ ↦ exp_ne_zero _)
  exact ⟨aemeasurable_of_aemeasurable_exp hf.aemeasurable,
    aemeasurable_of_aemeasurable_exp hg.aemeasurable⟩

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

/-- Tilting is insensitive to adding a constant to the potential: the normalization absorbs the
factor `exp c`. No integrability is needed, since without it both tilts are zero. -/
@[simp]
theorem tilted_add_const {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (c : ℝ) :
    μ.tilted (fun x ↦ f x + c) = μ.tilted f := by
  simp only [Measure.tilted, exp_add, integral_mul_const, mul_div_mul_right _ _ (exp_pos c).ne']

/-- A tilt of `μ` by `f` is nonzero exactly when `μ` is nonzero and `exp f` is `μ`-integrable. -/
theorem tilted_ne_zero_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} :
    μ.tilted f ≠ 0 ↔ μ ≠ 0 ∧ Integrable (fun x ↦ exp (f x)) μ := by
  refine ⟨fun h ↦ ⟨?_, by_contra fun hf ↦ h (tilted_of_not_integrable hf)⟩, fun ⟨h0, hf⟩ ↦ ?_⟩
  · rintro rfl
    exact h (tilted_zero_measure f)
  · have : NeZero μ := ⟨h0⟩
    have := isProbabilityMeasure_tilted hf
    exact IsProbabilityMeasure.ne_zero _

/-- Tilting a finite measure by a function with values in `[a, b]` gives a comparable measure. The
normalising constant `log ∫ exp f` shifts both exponents, so their difference is still `b - a`. -/
theorem smul_le_and_le_smul_tilted {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {a b : ℝ} (hf : AEMeasurable f μ)
    (h : ∀ᵐ x ∂μ, f x ∈ Set.Icc a b) :
    ENNReal.ofReal (Real.exp (a - Real.log (∫ x, Real.exp (f x) ∂μ))) • μ ≤ μ.tilted f ∧
      μ.tilted f ≤ ENNReal.ofReal (Real.exp (b - Real.log (∫ x, Real.exp (f x) ∂μ))) • μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have hZ : 0 < ∫ x, Real.exp (f x) ∂μ := integral_exp_pos <|
    .of_mem_Icc (Real.exp a) (Real.exp b) (by fun_prop) <| h.mono fun x hx ↦
      ⟨Real.exp_le_exp.2 hx.1, Real.exp_le_exp.2 hx.2⟩
  have hexp : μ.tilted f = μ.withDensity fun x ↦
      ENNReal.ofReal (Real.exp (f x - Real.log (∫ x, Real.exp (f x) ∂μ))) := by
    simp_rw [Measure.tilted, Real.exp_sub, Real.exp_log hZ]
  rw [hexp]
  simpa using smul_le_and_le_smul_withDensity_exp (ρ := μ) (f := 0)
    (g := fun x ↦ f x - Real.log (∫ x, Real.exp (f x) ∂μ))
    (a := a - Real.log (∫ x, Real.exp (f x) ∂μ)) (b := b - Real.log (∫ x, Real.exp (f x) ∂μ))
    (h.mono fun x hx ↦ by simpa using hx)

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

/-- If `μ` is not σ-finite, then no `exp ∘ f` is `μ`-integrable, so every tilted measure is `0`. -/
@[simp]
theorem tilted_of_not_sigmaFinite {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : ¬SigmaFinite μ) (f : α → ℝ) : μ.tilted f = 0 :=
  tilted_of_not_integrable fun h ↦ hμ (sigmaFinite_of_integrable_exp h)

/-- If `μ {b}` is not zero, then the mass of `a` under `μ.tilted f` is at most
`μ {a} / μ {b} * exp (f a - f b)`. Unlike the exact mass, the bound does not contain the
normalizing constant. The points need not be measurable. If `μ {b}` is infinite, then all tilted
measures are zero. -/
theorem measureReal_tilted_singleton_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {b : α}
    (hb : μ {b} ≠ 0) (f : α → ℝ) (a : α) :
    (μ.tilted f).real {a} ≤ μ.real {a} / μ.real {b} * exp (f a - f b) := by
  by_cases hf : Integrable (fun x ↦ exp (f x)) μ; swap
  · simp only [tilted_of_not_integrable hf, measureReal_zero, Pi.zero_apply]
    positivity
  have : SigmaFinite μ := sigmaFinite_of_integrable_exp hf
  have _ : 0 < μ.real {b} := measureReal_nonneg.lt_of_ne
    ((measureReal_ne_zero_iff measure_singleton_lt_top.ne).2 hb).symm
  have hx (x : α) : ∫⁻ y in {x}, ENNReal.ofReal (exp (f y)) ∂μ =
      ENNReal.ofReal (exp (f x)) * μ {x} := by
    rw [← setLIntegral_const]
    exact le_antisymm
      (setLIntegral_mono_ae aemeasurable_const (.of_forall fun y hy ↦ by rw [hy]))
      (setLIntegral_mono_ae hf.aemeasurable.ennreal_ofReal.restrict
        (.of_forall fun y hy ↦ by rw [hy]))
  have hZ : exp (f b) * μ.real {b} ≤ (∫⁻ x, ENNReal.ofReal (exp (f x)) ∂μ).toReal := by
    have h := ENNReal.toReal_mono hf.lintegral_lt_top.ne
      ((hx b).symm.trans_le (setLIntegral_le_lintegral _ _))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le] at h
  calc (μ.tilted f).real {a}
      = exp (f a) * μ.real {a} / (∫⁻ x, ENNReal.ofReal (exp (f x)) ∂μ).toReal := by
        rw [measureReal_def, TauCeti.tilted_apply_eq_div hf, hx, ENNReal.toReal_div]
        simp [(exp_pos _).le, measureReal_def]
    _ ≤ exp (f a) * μ.real {a} / (exp (f b) * μ.real {b}) := by gcongr
    _ = μ.real {a} / μ.real {b} * exp (f a - f b) := by rw [exp_sub]; field_simp

end MeasureTheory.Measure
