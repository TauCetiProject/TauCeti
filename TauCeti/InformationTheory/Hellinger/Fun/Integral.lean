/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.InformationTheory.ChiSquaredDivergence.Basic
public import TauCeti.InformationTheory.Hellinger.Basic
public import TauCeti.InformationTheory.Hellinger.Fun.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.SingularPart

/-!
# The integral of the Hellinger function along a density

For measures `μ` and `ν`, the Hellinger divergence of order `a` is the integral of
`hellingerFun a (dμ/dν)` against `ν`, plus the mass of the part of `μ` singular to `ν` multiplied by
the slope at infinity of `hellingerFun a`. This slope is `a / (1 - a)` for `a < 1` and `∞` for
`1 ≤ a`. This file computes that sum from the Hellinger integral `H = hellingerIntegral a μ ν` and
the masses of the measures. If `D` is the sum, then for all σ-finite measures, with values in
`ℝ≥0∞`:

* `H + (1 - a) D = (1 - a) ν(X) + a μ(X)` for `0 ≤ a < 1`;
* `H + (a - 1) ν(X) = a μ(X) + (a - 1) D` for `1 ≤ a`.

The sum is the Kullback–Leibler divergence at order `1`, for finite measures, and it is the squared
Hellinger distance at order `1 / 2` and the chi-squared divergence at order `2`, for probability
measures.

## Main results

* `TauCeti.hellingerIntegral_add_mul_lintegral_hellingerFun`,
  `TauCeti.hellingerIntegral_add_mul_measure_univ`: the two identities above.
* `TauCeti.integrable_hellingerFun_rnDeriv_iff`, `TauCeti.integral_hellingerFun_rnDeriv`: for finite
  measures and `a ≠ 1`, the function is integrable along the density if and only if `(dμ/dν) ^ a`
  is; if `(dμ/dν) ^ a` is integrable, the value of its Bochner integral.
* `TauCeti.lintegral_hellingerFun_rnDeriv_ne_top`,
  `TauCeti.lintegral_hellingerFun_rnDeriv_add_top_mul_ne_top_iff`: for finite measures, the
  integral is finite if `0 ≤ a < 1`; for `1 < a` the sum is finite if and only if `μ ≪ ν` and
  `(dμ/dν) ^ a` is integrable.
* `TauCeti.ofReal_sqHellinger_eq_lintegral_hellingerFun`,
  `TauCeti.klDiv_eq_lintegral_hellingerFun`, `TauCeti.chiSqDiv_eq_lintegral_hellingerFun`: the
  order `1 / 2` for probability measures, the order `1` for finite measures and the order `2` for
  probability measures.

## Provenance

`integrable_hellingerFun_rnDeriv_iff` and `integral_hellingerFun_rnDeriv` are adapted from Statlib
(https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2024 Rémy Degenne: file `Statlib/Divergence/Hellinger/HellingerFun.lean`
by Rémy Degenne and Lorenzo Luccioli, declarations `integrable_hellingerFun_iff_integrable_rpow` and
`integral_hellingerFun_of_pos_of_ne_one_of_integrable`; that file is adapted from
testing-lower-bounds (https://github.com/RemyDegenne/testing-lower-bounds).
-/

public section

open InformationTheory MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {a : ℝ}

/-! ### The Hellinger integral -/

/-- For `0 ≤ a < 1` and a finite density value `p`,
`p ^ a + (1 - a) * hellingerFun a p = (1 - a) + a * p`, in `ℝ≥0∞`. -/
private theorem rpow_add_mul_ofReal_hellingerFun (ha0 : 0 ≤ a) (ha1 : a < 1) {p : ℝ≥0∞}
    (hp : p ≠ ∞) :
    p ^ a + ENNReal.ofReal (1 - a) * ENNReal.ofReal (hellingerFun a p.toReal) =
      ENNReal.ofReal (1 - a) + ENNReal.ofReal a * p := by
  have h1 : 0 < 1 - a := sub_pos.2 ha1
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t = p :=
    ⟨p.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp⟩
  rw [ENNReal.toReal_ofReal ht, ENNReal.ofReal_rpow_of_nonneg ht ha0, ← ENNReal.ofReal_mul h1.le,
    ← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_add (Real.rpow_nonneg ht a)
      (mul_nonneg h1.le (hellingerFun_nonneg ha0 ht)),
    ← ENNReal.ofReal_add h1.le (mul_nonneg ha0 ht), hellingerFun_of_ne_one ha1.ne]
  have h2 : a - 1 ≠ 0 := sub_ne_zero.2 ha1.ne
  congr 1
  field_simp
  ring

/-- For `1 < a` and a finite density value `p`,
`p ^ a + (a - 1) = a * p + (a - 1) * hellingerFun a p`, in `ℝ≥0∞`. -/
private theorem rpow_add_ofReal_eq_add_mul_hellingerFun (ha : 1 < a) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    p ^ a + ENNReal.ofReal (a - 1) =
      ENNReal.ofReal a * p + ENNReal.ofReal (a - 1) * ENNReal.ofReal (hellingerFun a p.toReal) := by
  have h1 : 0 < a - 1 := sub_pos.2 ha
  have ha0 : 0 ≤ a := zero_le_one.trans ha.le
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t = p :=
    ⟨p.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp⟩
  rw [ENNReal.toReal_ofReal ht, ENNReal.ofReal_rpow_of_nonneg ht ha0, ← ENNReal.ofReal_mul h1.le,
    ← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_add (Real.rpow_nonneg ht a) h1.le,
    ← ENNReal.ofReal_add (mul_nonneg ha0 ht) (mul_nonneg h1.le (hellingerFun_nonneg ha0 ht)),
    hellingerFun_of_ne_one ha.ne']
  congr 1
  field_simp
  ring

private theorem measurable_ofReal_hellingerFun_rnDeriv (a : ℝ) (μ ν : Measure X) :
    Measurable fun x ↦ ENNReal.ofReal (hellingerFun a (μ.rnDeriv ν x).toReal) := by
  fun_prop

/-- **The Hellinger divergence and the Hellinger integral, for an order in `[0, 1]`.** The sum in
parentheses is, for `a < 1`, the `f`-divergence of `hellingerFun a`, whose slope at infinity is
`a / (1 - a)`. For `a = 1` its coefficient is `0`, and both sides are `μ univ`. -/
theorem hellingerIntegral_add_mul_lintegral_hellingerFun (μ ν : Measure X) [SigmaFinite μ]
    [SigmaFinite ν] (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    hellingerIntegral a μ ν + ENNReal.ofReal (1 - a) *
        (∫⁻ x, ENNReal.ofReal (hellingerFun a (μ.rnDeriv ν x).toReal) ∂ν +
          ENNReal.ofReal (a / (1 - a)) * μ.singularPart ν univ) =
      ENNReal.ofReal (1 - a) * ν univ + ENNReal.ofReal a * μ univ := by
  rcases ha1.eq_or_lt with rfl | ha1
  · simp
  have h1 : 0 < 1 - a := sub_pos.2 ha1
  have hint : ∫⁻ x, μ.rnDeriv ν x ^ a ∂ν + ENNReal.ofReal (1 - a) *
        ∫⁻ x, ENNReal.ofReal (hellingerFun a (μ.rnDeriv ν x).toReal) ∂ν =
      ENNReal.ofReal (1 - a) * ν univ + ENNReal.ofReal a * ∫⁻ x, μ.rnDeriv ν x ∂ν := by
    rw [← lintegral_const_mul _ (measurable_ofReal_hellingerFun_rnDeriv a μ ν),
      ← lintegral_add_left ((μ.measurable_rnDeriv ν).pow_const a),
      ← lintegral_const_mul _ (μ.measurable_rnDeriv ν), ← lintegral_const,
      ← lintegral_add_left measurable_const]
    refine lintegral_congr_ae ?_
    filter_upwards [μ.rnDeriv_ne_top ν] with x hx using rpow_add_mul_ofReal_hellingerFun ha0 ha1 hx
  rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl ha1), mul_add, ← mul_assoc,
    ← ENNReal.ofReal_mul h1.le, mul_div_cancel₀ _ h1.ne', ← add_assoc, hint, add_assoc, ← mul_add,
    Measure.lintegral_rnDeriv_add_singularPart_univ]

/-- **The Hellinger divergence and the Hellinger integral, for an order in `[1, ∞)`.** The sum in
parentheses is the `f`-divergence of `hellingerFun a`, whose slope at infinity is `∞`. Both sides
are `∞` if `1 < a` and `μ` is not absolutely continuous with respect to `ν`. -/
theorem hellingerIntegral_add_mul_measure_univ (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν]
    (ha : 1 ≤ a) :
    hellingerIntegral a μ ν + ENNReal.ofReal (a - 1) * ν univ =
      ENNReal.ofReal a * μ univ + ENNReal.ofReal (a - 1) *
        (∫⁻ x, ENNReal.ofReal (hellingerFun a (μ.rnDeriv ν x).toReal) ∂ν +
          ∞ * μ.singularPart ν univ) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have h1 : ENNReal.ofReal (a - 1) ≠ 0 := by simpa using ha
  by_cases hμν : μ ≪ ν
  · -- The pointwise identity, integrated against `ν`.
    have hint : ∫⁻ x, (μ.rnDeriv ν x ^ a + ENNReal.ofReal (a - 1)) ∂ν =
        ∫⁻ x, (ENNReal.ofReal a * μ.rnDeriv ν x +
          ENNReal.ofReal (a - 1) * ENNReal.ofReal (hellingerFun a (μ.rnDeriv ν x).toReal)) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [μ.rnDeriv_ne_top ν] with x hx
        using rpow_add_ofReal_eq_add_mul_hellingerFun ha hx
    rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
      lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const,
      Measure.lintegral_rnDeriv hμν] at hint
    simpa [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inr hμν),
      (Measure.singularPart_eq_zero μ ν).2 hμν] using hint
  · have hs : μ.singularPart ν univ ≠ 0 := by
      rwa [ne_eq, Measure.measure_univ_eq_zero, Measure.singularPart_eq_zero]
    rw [hellingerIntegral_eq_top_of_not_absolutelyContinuous ha hμν, ENNReal.top_mul hs, add_top,
      ENNReal.mul_top h1, add_top, top_add]

/-! ### Integrability and finiteness -/

/-- For finite measures and `a ≠ 1`, the Hellinger function of order `a` is integrable along the
density `dμ/dν` if and only if `(dμ/dν) ^ a` is integrable. -/
theorem integrable_hellingerFun_rnDeriv_iff [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ha : a ≠ 1) :
    Integrable (fun x ↦ hellingerFun a (μ.rnDeriv ν x).toReal) ν ↔
      Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ a) ν := by
  have h1 : IsUnit (a - 1)⁻¹ := (inv_ne_zero (sub_ne_zero.2 ha)).isUnit
  have hp : Integrable (fun x ↦ 1 + a * ((μ.rnDeriv ν x).toReal - 1)) ν :=
    (integrable_const 1).add
      ((Measure.integrable_toReal_rnDeriv.sub (integrable_const 1)).const_mul a)
  simp only [hellingerFun_of_ne_one ha, div_eq_mul_inv, integrable_mul_const_iff h1, sub_sub]
  simp only [sub_eq_add_neg (_ ^ a)]
  exact integrable_add_iff_integrable_left' hp.neg

/-- The Bochner integral of the Hellinger function of order `a ≠ 1` along the density `dμ/dν`, for
finite measures such that `(dμ/dν) ^ a` is integrable. -/
theorem integral_hellingerFun_rnDeriv [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ha : a ≠ 1)
    (hint : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ a) ν) :
    ∫ x, hellingerFun a (μ.rnDeriv ν x).toReal ∂ν =
      (∫ x, (μ.rnDeriv ν x).toReal ^ a ∂ν - (1 - a) * ν.real univ -
        a * (μ.real univ - (μ.singularPart ν).real univ)) / (a - 1) := by
  have hp : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν := Measure.integrable_toReal_rnDeriv
  have h₁ : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ a - 1) ν := hint.sub (integrable_const 1)
  have h₂ : Integrable (fun x ↦ a * ((μ.rnDeriv ν x).toReal - 1)) ν :=
    (hp.sub (integrable_const 1)).const_mul a
  simp only [hellingerFun_of_ne_one ha]
  rw [integral_div, integral_sub h₁ h₂, integral_sub hint (integrable_const 1),
    integral_const_mul, integral_sub hp (integrable_const 1), Measure.integral_toReal_rnDeriv',
    integral_const, smul_eq_mul, mul_one]
  ring

/-- For finite measures and `0 ≤ a`, `a ≠ 1`, the lower integral of the Hellinger function of order
`a` along the density `dμ/dν` is finite if and only if `(dμ/dν) ^ a` is integrable. -/
theorem lintegral_hellingerFun_rnDeriv_ne_top_iff [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ha0 : 0 ≤ a) (ha1 : a ≠ 1) :
    ∫⁻ x, ENNReal.ofReal (hellingerFun a (μ.rnDeriv ν x).toReal) ∂ν ≠ ∞ ↔
      Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ a) ν := by
  rw [← integrable_hellingerFun_rnDeriv_iff ha1]
  exact lintegral_ofReal_ne_top_iff_integrable
    (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun _ ↦ hellingerFun_nonneg ha0 ENNReal.toReal_nonneg)

/-- For finite measures and `0 ≤ a < 1`, the lower integral of the Hellinger function of order `a`
along the density `dμ/dν` is finite. -/
theorem lintegral_hellingerFun_rnDeriv_ne_top [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∫⁻ x, ENNReal.ofReal (hellingerFun a (μ.rnDeriv ν x).toReal) ∂ν ≠ ∞ :=
  (lintegral_hellingerFun_rnDeriv_ne_top_iff ha0 ha1.ne).2
    (integrable_toReal_rnDeriv_rpow (hellingerIntegral_lt_top ha0 ha1.le).ne)

/-- **Finiteness of the Hellinger divergence of order `1 < a`.** For finite measures, the sum of the
integral of `hellingerFun a` along the density and of the singular term is finite if and only if
`μ ≪ ν` and `(dμ/dν) ^ a` is integrable. -/
theorem lintegral_hellingerFun_rnDeriv_add_top_mul_ne_top_iff [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (ha : 1 < a) :
    ∫⁻ x, ENNReal.ofReal (hellingerFun a (μ.rnDeriv ν x).toReal) ∂ν +
        ∞ * μ.singularPart ν univ ≠ ∞ ↔
      μ ≪ ν ∧ Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ a) ν := by
  rw [ENNReal.add_ne_top,
    lintegral_hellingerFun_rnDeriv_ne_top_iff (zero_le_one.trans ha.le) ha.ne', and_comm]
  refine and_congr_left' ?_
  rw [← Measure.singularPart_eq_zero, ← Measure.measure_univ_eq_zero]
  by_cases h : μ.singularPart ν univ = 0 <;> simp [h]

/-! ### The orders `1 / 2`, `1` and `2` -/

/-- The squared Hellinger distance of two probability measures is the `f`-divergence of
`hellingerFun (1 / 2)`, whose slope at infinity is `1`. -/
theorem ofReal_sqHellinger_eq_lintegral_hellingerFun (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ENNReal.ofReal (sqHellinger μ ν) =
      ∫⁻ x, ENNReal.ofReal (hellingerFun (1 / 2) (μ.rnDeriv ν x).toReal) ∂ν +
        μ.singularPart ν univ := by
  have h := hellingerIntegral_add_mul_lintegral_hellingerFun μ ν (a := 1 / 2) (by norm_num)
    (by norm_num)
  have hD : ∫⁻ x, ENNReal.ofReal (hellingerFun (1 / 2) (μ.rnDeriv ν x).toReal) ∂ν ≠ ∞ :=
    lintegral_hellingerFun_rnDeriv_ne_top (by norm_num) (by norm_num)
  set D := ∫⁻ x, ENNReal.ofReal (hellingerFun (1 / 2) (μ.rnDeriv ν x).toReal) ∂ν
  have hE : D + μ.singularPart ν univ ≠ ∞ := ENNReal.add_ne_top.2 ⟨hD, measure_ne_top _ _⟩
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hslope : (1 / 2 : ℝ) / (1 / 2) = 1 := by norm_num
  simp only [hellingerIntegral_one_half, hhalf, hslope, ENNReal.ofReal_one, one_mul, measure_univ,
    mul_one] at h
  -- All the terms are finite, so the identity can be read in `ℝ`.
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE),
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hellingerAffinity_nonneg μ ν),
    ENNReal.toReal_ofReal one_half_pos.le] at hreal
  rw [← ENNReal.ofReal_toReal hE, sqHellinger_def]
  congr 1
  linarith

/-- The Kullback–Leibler divergence of two finite measures is the `f`-divergence of
`hellingerFun 1`, whose slope at infinity is `∞`. -/
theorem klDiv_eq_lintegral_hellingerFun (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv μ ν = ∫⁻ x, ENNReal.ofReal (hellingerFun 1 (μ.rnDeriv ν x).toReal) ∂ν +
      ∞ * μ.singularPart ν univ := by
  by_cases hμν : μ ≪ ν
  · simp [klDiv_eq_lintegral_klFun_of_ac hμν, (Measure.singularPart_eq_zero μ ν).2 hμν]
  · have hs : μ.singularPart ν univ ≠ 0 := by
      rwa [ne_eq, Measure.measure_univ_eq_zero, Measure.singularPart_eq_zero]
    rw [klDiv_of_not_ac hμν, ENNReal.top_mul hs, add_top]

/-- The chi-squared divergence of two probability measures is the `f`-divergence of
`hellingerFun 2`, whose slope at infinity is `∞`. -/
theorem chiSqDiv_eq_lintegral_hellingerFun (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    chiSqDiv μ ν = ∫⁻ x, ENNReal.ofReal (hellingerFun 2 (μ.rnDeriv ν x).toReal) ∂ν +
      ∞ * μ.singularPart ν univ := by
  have h := hellingerIntegral_add_mul_measure_univ μ ν one_le_two
  have hcoef : (2 : ℝ) - 1 = 1 := by norm_num
  simp only [← one_add_chiSqDiv_eq_hellingerIntegral, hcoef, ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat, one_mul, mul_one, measure_univ] at h
  -- `h` is `1 + chiSqDiv μ ν + 1 = 2 + _`.
  rw [add_right_comm, one_add_one_eq_two] at h
  exact (ENNReal.add_right_inj ENNReal.ofNat_ne_top).1 h

end TauCeti
