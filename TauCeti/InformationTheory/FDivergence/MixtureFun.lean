/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import TauCeti.Analysis.Convex.Recession.ENNReal
import TauCeti.Analysis.Convex.ENNReal
import TauCeti.MeasureTheory.Constructions.BorelSpace.Convex
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.Decomposition.SingularPart

/-!
# The mixture function, and `f`-divergences as a single integral

Let `f : ℝ≥0∞ → ℝ≥0∞` be a function with slope at infinity `f'(∞)` (`TauCeti.derivAtTop f`). The
`f`-divergence of `μ` from `ν` is `∫⁻ f (dμ/dν) dν + f'(∞) * μₛ(X)`, where `μₛ` is the part of `μ`
singular to `ν`. The *mixture function* of `f` is

`mixtureFun f p = (1 - p) * f (p / (1 - p))` for `p < 1`, and `f'(∞)` for `p ≥ 1`.

With `p = dμ/d(μ + ν)`, so that `1 - p = dν/d(μ + ν)`, the two terms of the divergence are the
integral of the single function `mixtureFun f ∘ p` for `μ + ν`: the singular part of `μ` is the
restriction of `μ` to the set `{p = 1}`. This formula has no hypothesis of absolute continuity and
treats the two measures in the same way.

If `f` is convex on `[0, ∞)`, then the mixture function, which does not depend on the value `f ∞`,
is convex on `[0, 1]`. If moreover `f` is continuous on `[0, ∞)`, which convexity does not imply,
then the mixture function is continuous. For such an `f` a divergence is the integral of a
continuous convex function of a density with values in `[0, 1]`, to which the conditional Jensen
inequality and convergence theorems apply directly.

## Main definitions

* `TauCeti.mixtureFun f`: the mixture function of `f`.

## Main results

* `TauCeti.lintegral_comp_rnDeriv_add_derivAtTop_mul_singularPart`: the two terms of an
  `f`-divergence as a single integral for `μ + ν`.
* `TauCeti.mixtureFun_mono`, `TauCeti.mixtureFun_const_mul`, `ConvexOn.mixtureFun_add`: monotonicity
  and linearity in `f`.
* `ConvexOn.convexOn_mixtureFun`: the mixture function is convex on `[0, 1]` if `f` is convex on
  `[0, ∞)`.
* `ConvexOn.continuous_mixtureFun`: it is continuous if `f` is also continuous on `[0, ∞)`.
* `ConvexOn.mixtureFun_le`: the mixture function lies below its chord on `[0, 1]`.
* `ConvexOn.lintegral_comp_rnDeriv_add_derivAtTop_mul_singularPart_le`: the divergence is at most
  `f 0 * ν(X) + f'(∞) * μ(X)`, its value for mutually singular measures.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne, by Rémy
Degenne and Lorenzo Luccioli: file `Statlib/Divergence/FDiv/DivFunction/DerivAtTop.lean`,
declarations `DivFunction.mixtureFun` and `DivFunction.continuous_mixtureFun`, and file
`Statlib/Divergence/FDiv/Basic.lean`, declarations `fDiv_eq_lintegral_mixtureFun` and
`fDiv_le_zero_add_top`. The first file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {f g : ℝ≥0∞ → ℝ≥0∞} {p q : ℝ≥0∞}

/-- The mixture function of `f`: `p ↦ (1 - p) * f (p / (1 - p))` on `[0, 1)`, extended by the slope
at infinity of `f` on `[1, ∞]`. If `p` is the density of `μ` with respect to `μ + ν`, then the
`f`-divergence of `μ` from `ν` is the integral of `mixtureFun f ∘ p` for `μ + ν`. -/
noncomputable def mixtureFun (f : ℝ≥0∞ → ℝ≥0∞) (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p < 1 then (1 - p) * f (p / (1 - p)) else derivAtTop f

theorem mixtureFun_of_lt_one (hp : p < 1) : mixtureFun f p = (1 - p) * f (p / (1 - p)) :=
  ite_eq_left hp

theorem mixtureFun_of_one_le (hp : 1 ≤ p) : mixtureFun f p = derivAtTop f :=
  ite_eq_right hp.not_gt

@[simp]
theorem mixtureFun_zero_right (f : ℝ≥0∞ → ℝ≥0∞) : mixtureFun f 0 = f 0 := by
  simp [mixtureFun_of_lt_one]

@[simp]
theorem mixtureFun_one_right (f : ℝ≥0∞ → ℝ≥0∞) : mixtureFun f 1 = derivAtTop f :=
  mixtureFun_of_one_le le_rfl

/-- The mixture function in terms of two weights `p` and `q ≠ 0` with sum `1`. -/
theorem mixtureFun_of_add_eq_one (hpq : p + q = 1) (hq : q ≠ 0) :
    mixtureFun f p = q * f (p / q) := by
  have hp : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hpq ▸ le_self_add)
  rw [mixtureFun_of_lt_one (hpq ▸ ENNReal.lt_add_right hp hq),
    ENNReal.sub_eq_of_eq_add_rev hp hpq.symm]

@[simp]
theorem mixtureFun_inv_two (f : ℝ≥0∞ → ℝ≥0∞) : mixtureFun f 2⁻¹ = 2⁻¹ * f 1 := by
  rw [mixtureFun_of_add_eq_one ENNReal.inv_two_add_inv_two (by simp),
    ENNReal.div_self (by simp) (by simp)]

/-- The mixture function is monotone in the function, compared at finite points. -/
theorem mixtureFun_mono (h : ∀ x ≠ ∞, f x ≤ g x) (p : ℝ≥0∞) : mixtureFun f p ≤ mixtureFun g p := by
  rcases lt_or_ge p 1 with hp | hp
  · rw [mixtureFun_of_lt_one hp, mixtureFun_of_lt_one hp]
    gcongr
    exact h _ (ENNReal.div_ne_top hp.ne_top (tsub_pos_of_lt hp).ne')
  · rw [mixtureFun_of_one_le hp, mixtureFun_of_one_le hp]
    exact derivAtTop_mono (eventually_mem_nhdsWithin.mono fun y hy ↦ h y (ne_of_lt hy))

@[simp]
theorem mixtureFun_zero_left (p : ℝ≥0∞) : mixtureFun 0 p = 0 := by
  rcases lt_or_ge p 1 with hp | hp
  · simp [mixtureFun_of_lt_one hp]
  · simp [mixtureFun_of_one_le hp]

/-- The mixture function is homogeneous in the function, for constants `c ≠ ∞`. -/
theorem mixtureFun_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (f : ℝ≥0∞ → ℝ≥0∞) (p : ℝ≥0∞) :
    mixtureFun (fun y ↦ c * f y) p = c * mixtureFun f p := by
  rcases lt_or_ge p 1 with hp | hp
  · rw [mixtureFun_of_lt_one hp, mixtureFun_of_lt_one hp, mul_left_comm]
  · rw [mixtureFun_of_one_le hp, mixtureFun_of_one_le hp, derivAtTop_const_mul hc]

theorem measurable_mixtureFun (hf : Measurable f) : Measurable (mixtureFun f) := by
  have hsub : Measurable fun p : ℝ≥0∞ ↦ 1 - p := measurable_const.sub measurable_id
  exact Measurable.ite measurableSet_Iio (hsub.mul (hf.comp (measurable_id.div hsub)))
    measurable_const

section Integral

variable {α : Type*} [MeasurableSpace α]

/-- **An `f`-divergence as a single integral.** For σ-finite measures, the sum of the integral of
`f` along the density of `μ` with respect to `ν` and of the slope at infinity of `f` times the mass
of the singular part of `μ` is the integral, for `μ + ν`, of the mixture function of `f` along the
density of `μ` with respect to `μ + ν`. -/
theorem lintegral_comp_rnDeriv_add_derivAtTop_mul_singularPart (hf : Measurable f)
    (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    ∫⁻ x, f (μ.rnDeriv ν x) ∂ν + derivAtTop f * μ.singularPart ν univ =
      ∫⁻ x, mixtureFun f (μ.rnDeriv (μ + ν) x) ∂(μ + ν) := by
  have hμ : μ ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hν : ν ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right' μ
  set p := μ.rnDeriv (μ + ν)
  set q := ν.rnDeriv (μ + ν)
  have hp : Measurable p := μ.measurable_rnDeriv _
  have hq : Measurable q := ν.measurable_rnDeriv _
  have hN : MeasurableSet {x | q x = 0} := hq (measurableSet_singleton 0)
  have hνN : ν {x | q x = 0} = 0 :=
    measure_eq_zero_iff_ae_notMem.2 ((Measure.rnDeriv_pos hν).mono fun _ hx ↦ hx.ne')
  -- both terms are integrals for `μ + ν`
  have h1 : ∫⁻ x, f (μ.rnDeriv ν x) ∂ν = ∫⁻ x, q x * f (p x / q x) ∂(μ + ν) := by
    rw [lintegral_rnDeriv_mul hν (f := fun x ↦ f (p x / q x))
      (hf.comp (hp.div hq)).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_eq_div_rnDeriv_add μ ν] with x hx
    rw [hx]
  have h2 : derivAtTop f * μ.singularPart ν univ =
      ∫⁻ x, {x | q x = 0}.indicator (fun _ ↦ derivAtTop f) x ∂(μ + ν) := by
    rw [lintegral_indicator hN, setLIntegral_const, add_apply, hνN, add_zero,
      Measure.singularPart_eq_restrict_setOf_rnDeriv_eq_zero hμ hν, Measure.restrict_apply_univ]
  rw [h1, h2, ← lintegral_add_right _ (measurable_const.indicator hN)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_rnDeriv_add_rnDeriv_eq_one μ ν] with x (hx : p x + q x = 1)
  by_cases hqx : q x = 0
  · have hpx : p x = 1 := by simpa [hqx] using hx
    simp [hqx, hpx]
  · rw [mixtureFun_of_add_eq_one hx hqx]
    simp [hqx]

end Integral

end TauCeti

open TauCeti

namespace ConvexOn

variable {f g : ℝ≥0∞ → ℝ≥0∞}

/-- The mixture function is additive on functions which are convex on `[0, ∞)`. -/
theorem mixtureFun_add (hf : ConvexOn ℝ≥0 (Iio ∞) f) (hg : ConvexOn ℝ≥0 (Iio ∞) g) (p : ℝ≥0∞) :
    mixtureFun (f + g) p = mixtureFun f p + mixtureFun g p := by
  rcases lt_or_ge p 1 with hp | hp
  · simp only [mixtureFun_of_lt_one hp, Pi.add_apply, mul_add]
  · simp only [mixtureFun_of_one_le hp, hf.derivAtTop_add hg]

/-- The mixture function of a function which is convex and continuous on `[0, ∞)` is continuous.
At `1` this is the convergence of `f y / y` to the slope at infinity of `f`. -/
theorem continuous_mixtureFun (hf : ConvexOn ℝ≥0 (Iio ∞) f) (hc : ContinuousOn f (Iio ∞)) :
    Continuous (mixtureFun f) := by
  have hsub : Continuous fun q : ℝ≥0∞ ↦ 1 - q := ENNReal.continuous_sub_left ENNReal.one_ne_top
  have hdiv {p : ℝ≥0∞} (hp : p < 1) : p / (1 - p) < ∞ :=
    ENNReal.div_lt_top (hp.trans ENNReal.one_lt_top).ne (tsub_pos_of_lt hp).ne'
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  rcases lt_trichotomy p 1 with hp | rfl | hp
  · have h1 : (1 : ℝ≥0∞) - p ≠ 0 := (tsub_pos_of_lt hp).ne'
    refine ContinuousAt.congr (f := fun q ↦ (1 - q) * f (q / (1 - q))) ?_
      (eventuallyEq_of_mem (Iio_mem_nhds hp) fun q hq ↦ (mixtureFun_of_lt_one hq).symm)
    refine ENNReal.Tendsto.mul (hsub.tendsto p) (Or.inl h1) ?_ (Or.inr (by simp))
    exact (hc.continuousAt (Iio_mem_nhds (hdiv hp))).tendsto.comp
      (ENNReal.Tendsto.div tendsto_id (Or.inr h1) (hsub.tendsto p) (Or.inl (by simp)))
  · rw [ContinuousAt, mixtureFun_one_right, ← nhdsLT_sup_nhdsGE (1 : ℝ≥0∞), tendsto_sup]
    refine ⟨?_, tendsto_const_nhds.congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin fun q hq ↦ (mixtureFun_of_one_le hq).symm)⟩
    have hid : Tendsto (fun q : ℝ≥0∞ ↦ q) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    have hlim : Tendsto (fun q : ℝ≥0∞ ↦ q / (1 - q)) (𝓝[<] 1) (𝓝[<] ∞) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun q hq ↦ hdiv hq⟩
      have h0 : Tendsto (fun q : ℝ≥0∞ ↦ 1 - q) (𝓝[<] 1) (𝓝 0) := by
        simpa using (hsub.tendsto 1).mono_left nhdsWithin_le_nhds
      simpa [ENNReal.div_zero] using
        ENNReal.Tendsto.div hid (Or.inl one_ne_zero) h0 (Or.inr ENNReal.one_ne_top)
    have h := ENNReal.Tendsto.mul hid (Or.inl one_ne_zero)
      (hf.tendsto_div_derivAtTop.comp hlim) (Or.inr ENNReal.one_ne_top)
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ≥0∞)] with q hq
    have h1q : (1 : ℝ≥0∞) - q ≠ 0 := (tsub_pos_of_lt hq.2).ne'
    rw [mixtureFun_of_lt_one hq.2, Function.comp_apply, div_eq_mul_inv (f _),
      ENNReal.inv_div (Or.inl (ENNReal.sub_ne_top ENNReal.one_ne_top)) (Or.inl h1q), mul_left_comm,
      ENNReal.mul_div_cancel hq.1.ne' (hq.2.trans ENNReal.one_lt_top).ne, mul_comm]
  · exact continuousAt_const.congr
      (eventuallyEq_of_mem (Ioi_mem_nhds hp) fun q hq ↦ (mixtureFun_of_one_le hq.le).symm)

/-- Convexity of the mixture function between two points of `[0, 1)`, written with the weights
`pᵢ + qᵢ = 1`. -/
private theorem mixtureFun_le_of_ne_zero (hf : ConvexOn ℝ≥0 (Iio ∞) f) {u v p₁ p₂ q₁ q₂ : ℝ≥0}
    (huv : u + v = 1) (h₁ : p₁ + q₁ = 1) (h₂ : p₂ + q₂ = 1) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    mixtureFun f ↑(u * p₁ + v * p₂) ≤ u * mixtureFun f p₁ + v * mixtureFun f p₂ := by
  have hq : u * q₁ + v * q₂ ≠ 0 := by
    intro h
    obtain ⟨hu, hv⟩ := add_eq_zero.1 h
    simp [(mul_eq_zero.1 hu).resolve_right hq₁, (mul_eq_zero.1 hv).resolve_right hq₂] at huv
  have hsum : u * p₁ + v * p₂ + (u * q₁ + v * q₂) = 1 := by
    rw [add_add_add_comm, ← mul_add, ← mul_add, h₁, h₂, mul_one, mul_one, huv]
  rw [mixtureFun_of_add_eq_one (mod_cast hsum) (ENNReal.coe_ne_zero.2 hq),
    mixtureFun_of_add_eq_one (mod_cast h₁) (ENNReal.coe_ne_zero.2 hq₁),
    mixtureFun_of_add_eq_one (mod_cast h₂) (ENNReal.coe_ne_zero.2 hq₂)]
  have h := hf.add_mul_apply_div_le (u * q₁) (v * q₂)
    (ENNReal.div_lt_top (ENNReal.coe_ne_top (r := p₁)) (ENNReal.coe_ne_zero.2 hq₁))
    (ENNReal.div_lt_top (ENNReal.coe_ne_top (r := p₂)) (ENNReal.coe_ne_zero.2 hq₂))
  have hcancel (w p : ℝ≥0) {q : ℝ≥0} (hq : q ≠ 0) :
      ((w * q : ℝ≥0) : ℝ≥0∞) * (p / q) = (w * p : ℝ≥0) := by
    rw [← ENNReal.coe_div hq, ← ENNReal.coe_mul, mul_assoc, mul_div_cancel₀ _ hq]
  rw [hcancel u p₁ hq₁, hcancel v p₂ hq₂] at h
  simpa only [ENNReal.coe_add, ENNReal.coe_mul, mul_assoc] using h

/-- Convexity of the mixture function between a point of `[0, 1)` and the point `1`. -/
private theorem mixtureFun_mul_add_le (hf : ConvexOn ℝ≥0 (Iio ∞) f) {u v p q : ℝ≥0}
    (huv : u + v = 1) (hpq : p + q = 1) (hq : q ≠ 0) :
    mixtureFun f ↑(u * p + v) ≤ u * mixtureFun f p + v * derivAtTop f := by
  rcases eq_or_ne u 0 with rfl | hu
  · obtain rfl : v = 1 := by simpa using huv
    simp
  have huq : u * q ≠ 0 := mul_ne_zero hu hq
  have hsum : u * p + v + u * q = 1 := by
    rw [add_right_comm, ← mul_add, hpq, mul_one, huv]
  rw [mixtureFun_of_add_eq_one (mod_cast hsum) (ENNReal.coe_ne_zero.2 huq),
    mixtureFun_of_add_eq_one (mod_cast hpq) (ENNReal.coe_ne_zero.2 hq),
    ← ENNReal.coe_div huq, ← ENNReal.coe_div hq]
  have hx : (u * p + v) / (u * q) = p / q + v / (u * q) := by field_simp
  have hc : ((u * q : ℝ≥0) : ℝ≥0∞) * (v / (u * q) : ℝ≥0) = v := by
    rw [← ENNReal.coe_mul, mul_div_cancel₀ _ huq]
  calc ((u * q : ℝ≥0) : ℝ≥0∞) * f ((u * p + v) / (u * q) : ℝ≥0)
      ≤ (u * q : ℝ≥0) * (f (p / q : ℝ≥0) + derivAtTop f * (v / (u * q) : ℝ≥0)) := by
        rw [hx, ENNReal.coe_add]
        gcongr
        exact hf.apply_add_le_add_derivAtTop_mul _ ENNReal.coe_ne_top
    _ = u * (q * f (p / q : ℝ≥0)) + v * derivAtTop f := by
        rw [mul_add, mul_left_comm _ (derivAtTop f), hc, ENNReal.coe_mul]
        ring

/-- The mixture function of a function which is convex on `[0, ∞)` is convex on `[0, 1]`. -/
theorem convexOn_mixtureFun (hf : ConvexOn ℝ≥0 (Iio ∞) f) :
    ConvexOn ℝ≥0 (Iic 1) (mixtureFun f) := by
  refine ⟨convex_Iic 1, fun x hx y hy u v _ _ huv ↦ ?_⟩
  have hx' : x ≤ 1 := hx
  have hy' : y ≤ 1 := hy
  lift x to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top hx'
  lift y to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top hy'
  norm_cast at hx' hy'
  have hx1 : x + (1 - x) = 1 := add_tsub_cancel_of_le hx'
  have hy1 : y + (1 - y) = 1 := add_tsub_cancel_of_le hy'
  simp only [ENNReal.smul_def, smul_eq_mul]
  norm_cast
  rcases hx'.eq_or_lt with rfl | hxlt <;> rcases hy'.eq_or_lt with rfl | hylt
  · rw [mul_one, mul_one, huv, ← add_mul, ← ENNReal.coe_add, huv, ENNReal.coe_one, one_mul]
  · simpa [add_comm] using
      hf.mixtureFun_mul_add_le ((add_comm v u).trans huv) hy1 (tsub_pos_of_lt hylt).ne'
  · simpa using hf.mixtureFun_mul_add_le huv hx1 (tsub_pos_of_lt hxlt).ne'
  · exact hf.mixtureFun_le_of_ne_zero huv hx1 hy1 (tsub_pos_of_lt hxlt).ne'
      (tsub_pos_of_lt hylt).ne'

/-- The mixture function of a function which is convex on `[0, ∞)` lies below its chord on `[0, 1]`.
The point `p` is given by two weights `p + q = 1`. -/
theorem mixtureFun_le (hf : ConvexOn ℝ≥0 (Iio ∞) f) {p q : ℝ≥0∞} (hpq : p + q = 1) :
    mixtureFun f p ≤ q * f 0 + p * derivAtTop f := by
  lift p to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top (hpq ▸ le_self_add)
  lift q to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top (hpq ▸ le_add_self)
  norm_cast at hpq
  simpa using hf.mixtureFun_mul_add_le (p := 0) (q := 1) ((add_comm q p).trans hpq)
    (zero_add 1) one_ne_zero

/-- For `f` convex on `[0, ∞)` and σ-finite measures, the `f`-divergence of `μ` from `ν` is at most
`f 0 * ν(X) + f'(∞) * μ(X)`, which is its value when `μ` and `ν` are mutually singular. -/
theorem lintegral_comp_rnDeriv_add_derivAtTop_mul_singularPart_le (hf : ConvexOn ℝ≥0 (Iio ∞) f)
    {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    ∫⁻ x, f (μ.rnDeriv ν x) ∂ν + derivAtTop f * μ.singularPart ν univ ≤
      f 0 * ν univ + derivAtTop f * μ univ := by
  have hμ : μ ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hν : ν ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right' μ
  calc ∫⁻ x, f (μ.rnDeriv ν x) ∂ν + derivAtTop f * μ.singularPart ν univ
      = ∫⁻ x, mixtureFun f (μ.rnDeriv (μ + ν) x) ∂(μ + ν) :=
        lintegral_comp_rnDeriv_add_derivAtTop_mul_singularPart hf.measurable_ennreal μ ν
    _ ≤ ∫⁻ x, (ν.rnDeriv (μ + ν) x * f 0 + μ.rnDeriv (μ + ν) x * derivAtTop f) ∂(μ + ν) :=
        lintegral_mono_ae <| (Measure.ae_rnDeriv_add_rnDeriv_eq_one μ ν).mono
          fun x hx ↦ hf.mixtureFun_le hx
    _ = f 0 * ν univ + derivAtTop f * μ univ := by
        rw [lintegral_add_left ((ν.measurable_rnDeriv _).mul_const _),
          lintegral_mul_const _ (ν.measurable_rnDeriv _),
          lintegral_mul_const _ (μ.measurable_rnDeriv _), Measure.lintegral_rnDeriv hμ,
          Measure.lintegral_rnDeriv hν, mul_comm (f 0), mul_comm (derivAtTop f)]

end ConvexOn
