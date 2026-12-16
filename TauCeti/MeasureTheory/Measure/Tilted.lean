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

## The tilted law of a weight sequence

For weights `w : ℕ → ℝ≥0∞` and `t ∈ [0, ∞]`, let `Φ(t) = ∑ w_k t^k`. The *tilted law*
`TauCeti.Probability.tiltedLaw w t` is the measure on `ℕ` with mass `w_k t^k / Φ(t)` at `k`; it is
the zero measure when `Φ(t)` is `0` or `∞`.

* `TauCeti.Probability.tiltedLaw_def`: the defining sum-of-Dirac-masses formula.
* `TauCeti.Probability.tiltedLaw_singleton`: the mass of the law at a singleton.
* `TauCeti.Probability.isProbabilityMeasure_tiltedLaw`: for `0 < Φ(t) < ∞` it is a probability
  measure.
* `TauCeti.Probability.tiltedLaw_eq_zero_iff`: it is the zero measure exactly when `Φ(t)` is `0`
  or `∞`, so it is always a zero or probability measure
  (`TauCeti.Probability.isZeroOrProbabilityMeasure_tiltedLaw`).
* `TauCeti.Probability.tiltedLaw_eq_tilted`: for finite weights and `t > 0`, it is the
  exponential tilt `Measure.tilted` of the weight measure `∑ w_k δ_k` by `k ↦ k log t`.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probability Surveys 9 (2012), (3.6), Lemmas 4.1 and 4.2, pp. 7–11.
* The tilted law of a weight sequence is ported in part from random-trees-lean v1.0.1
  (I. Kortchemski), modules `BGW.Probability.WeightedFinite` (laws of normalized weights) and
  `BGW.Probability.BridgeConvergence.TiltedA2` (exponentially tilted step laws).
-/

public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal NNReal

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

/-! ### The tilted law of a weight sequence -/

namespace TauCeti.Probability

/-- The tilted law of the weights `w` at `t`: the measure on `ℕ` with mass `w_k t^k / Φ(t)` at
`k`, where `Φ(t) = ∑ w_j t^j`. It is the zero measure when `Φ(t)` is `0` or `∞`. -/
noncomputable def tiltedLaw (w : ℕ → ℝ≥0∞) (t : ℝ≥0∞) : Measure ℕ :=
  Measure.sum fun k ↦ (w k * t ^ k / ∑' j, w j * t ^ j) • Measure.dirac k

/-- The defining formula of `tiltedLaw`. -/
theorem tiltedLaw_def (w : ℕ → ℝ≥0∞) (t : ℝ≥0∞) :
    tiltedLaw w t =
      Measure.sum fun k ↦ (w k * t ^ k / ∑' j, w j * t ^ j) • Measure.dirac k := (rfl)

/-- The mass of the tilted law at `k` is `w_k t^k / Φ(t)`. -/
@[simp]
theorem tiltedLaw_singleton (w : ℕ → ℝ≥0∞) (t : ℝ≥0∞) (k : ℕ) :
    tiltedLaw w t {k} = w k * t ^ k / ∑' j, w j * t ^ j := by
  rw [tiltedLaw_def, Measure.sum_smul_dirac_singleton]

/-- When `0 < Φ(t) < ∞`, the tilted law is a probability measure. -/
theorem isProbabilityMeasure_tiltedLaw (w : ℕ → ℝ≥0∞) {t : ℝ≥0∞}
    (hΦ : ∑' k, w k * t ^ k ≠ 0) (hΦ' : ∑' k, w k * t ^ k ≠ ∞) :
    IsProbabilityMeasure (tiltedLaw w t) := by
  apply HasSum.isProbabilityMeasure_sum_dirac_ennreal
  apply CompleteLattice.summable.hasSum_iff.2
  simp only [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ENNReal.mul_inv_cancel hΦ hΦ']

/-- The tilted law is the zero measure exactly when `Φ(t)` is `0` or `∞`. -/
theorem tiltedLaw_eq_zero_iff (w : ℕ → ℝ≥0∞) (t : ℝ≥0∞) :
    tiltedLaw w t = 0 ↔ ∑' k, w k * t ^ k = 0 ∨ ∑' k, w k * t ^ k = ∞ := by
  refine ⟨fun h ↦ ?_, fun h ↦ Measure.ext_of_singleton fun k ↦ ?_⟩
  · by_contra hΦ
    push Not at hΦ
    have := isProbabilityMeasure_tiltedLaw w hΦ.1 hΦ.2
    exact IsProbabilityMeasure.ne_zero _ h
  · rw [tiltedLaw_singleton, FunLike.coe_zero, Pi.zero_apply]
    rcases h with h | h
    · rw [tsum_eq_zero_iff.1 h k, ENNReal.zero_div]
    · rw [h, ENNReal.div_top]

/-- Every tilted law is either the zero measure or a probability measure. -/
instance isZeroOrProbabilityMeasure_tiltedLaw (w : ℕ → ℝ≥0∞) (t : ℝ≥0∞) :
    IsZeroOrProbabilityMeasure (tiltedLaw w t) := by
  by_cases hΦ : ∑' k, w k * t ^ k = 0 ∨ ∑' k, w k * t ^ k = ∞
  · rw [(tiltedLaw_eq_zero_iff w t).2 hΦ]
    infer_instance
  · push Not at hΦ
    have := isProbabilityMeasure_tiltedLaw w hΦ.1 hΦ.2
    infer_instance

/-- For finite weights and `t > 0`, the tilted law is Mathlib's exponential tilt of the weight
measure `∑ w_k δ_k` by `k ↦ k log t`. When `Φ(t) = ∞` both sides are the zero measure. -/
theorem tiltedLaw_eq_tilted (w : ℕ → ℝ≥0) {t : ℝ} (ht : 0 < t) :
    tiltedLaw (fun k ↦ w k) (ENNReal.ofReal t) =
      (Measure.sum fun k ↦ (w k : ℝ≥0∞) • Measure.dirac k).tilted
        fun k ↦ (k : ℝ) * Real.log t := by
  apply Measure.ext_of_singleton
  intro k
  rw [tiltedLaw_singleton, TauCeti.tilted_singleton, Measure.sum_smul_dirac_singleton]
  have hpow (j : ℕ) : Real.exp ((j : ℝ) * Real.log t) = t ^ j := by
    rw [Real.exp_natCast_mul, Real.exp_log ht]
  have hint : ∫ x, Real.exp ((x : ℝ) * Real.log t) ∂
      (Measure.sum fun k ↦ (w k : ℝ≥0∞) • Measure.dirac k) =
      ∑' k, (w k : ℝ) * t ^ k := by
    rw [integral_sum_dirac (fun _ ↦ ENNReal.coe_ne_top)]
    apply tsum_congr
    intro j
    simp only [ENNReal.coe_toReal, hpow, smul_eq_mul]
  have hofReal (j : ℕ) : ENNReal.ofReal ((w j : ℝ) * t ^ j) =
      (w j : ℝ≥0∞) * ENNReal.ofReal t ^ j := by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_pow ht.le,
      ENNReal.ofReal_coe_nnreal]
  rw [hpow k, hint]
  by_cases hs : Summable fun j ↦ (w j : ℝ) * t ^ j
  · have hΦ : ∑' j, (w j : ℝ≥0∞) * ENNReal.ofReal t ^ j =
        ENNReal.ofReal (∑' j, (w j : ℝ) * t ^ j) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hs]
      exact tsum_congr fun j ↦ (hofReal j).symm
    rw [hΦ]
    by_cases hzero : ∑' j, (w j : ℝ) * t ^ j = 0
    · have hk : (w k : ℝ≥0∞) * ENNReal.ofReal t ^ k = 0 := by
        apply tsum_eq_zero_iff.mp ?_ k
        rw [hΦ, hzero, ENNReal.ofReal_zero]
      rw [hk, hzero]
      simp
    · have hpos : 0 < ∑' j, (w j : ℝ) * t ^ j :=
        lt_of_le_of_ne (tsum_nonneg fun j ↦ by positivity) (Ne.symm hzero)
      rw [← hofReal k, ← ENNReal.ofReal_div_of_pos hpos, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
  · let f : ℕ → ℝ≥0 := fun j ↦ w j * Real.toNNReal t ^ j
    have hs' : ¬Summable fun j ↦ (f j : ℝ) := by
      simpa [f, Real.coe_toNNReal _ ht.le] using hs
    have htop : ∑' j, (f j : ℝ≥0∞) = ∞ :=
      ENNReal.tsum_coe_eq_top_iff_not_summable_coe.mpr hs'
    have hΦ : ∑' j, (w j : ℝ≥0∞) * ENNReal.ofReal t ^ j = ∞ := by
      simpa [f, ← ENNReal.ofNNReal_toNNReal, ENNReal.coe_mul, ENNReal.coe_pow] using htop
    rw [hΦ, tsum_eq_zero_of_not_summable hs]
    simp

end TauCeti.Probability
