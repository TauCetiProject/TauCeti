/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hellinger.Basic
public import TauCeti.InformationTheory.JensenShannon.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Basic.ENNReal.Real
import TauCeti.InformationTheory.JensenShannon.Fun
import TauCeti.InformationTheory.JensenShannon.Integral
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.Smul

/-!
# The Jensen–Shannon divergence and Hellinger integrals

This file bounds the Jensen–Shannon divergence of two finite measures by their Hellinger integrals.

The bound is pointwise in the integral formula `TauCeti.jensenShannon_eq_lintegral`. For
`0 < α < 1`, let `u` and `v` be the densities of `μ` and `ν` with respect to the mixture
`ξ = α μ + (1 - α) ν`, so that `α u + (1 - α) v = 1` almost everywhere and
`JS_α(μ, ν) = ∫ (α u log u + (1 - α) v log v) dξ`. For an order `β ∈ (0, 1)`, the integrand is at
most a constant times `β u + (1 - β) v - u ^ β v ^ (1 - β)`, by `TauCeti.jensenShannonFun_le`, and
the integral of the last term is the Hellinger integral. For `α = 0` and `α = 1` the divergence and
the constant are `0`.

## Main results

* `TauCeti.jensenShannon_add_mul_hellingerIntegral_le`: the bound by the Hellinger integral `H_β`
  of any order `β ∈ (0, 1)`, for finite measures.
* `TauCeti.jensenShannon_add_hellingerIntegral_one_sub_le`: for the order `β = 1 - α` the constant
  is `1`, and `JS_α + H_{1-α} ≤ 1` for probability measures.
* `TauCeti.jensenShannon_le_sqrt_mul_sqHellinger`: the bound `√(α (1 - α)) h²` by the squared
  Hellinger distance, for probability measures.

## Provenance

The comparison with Hellinger integrals is adapted from Statlib
(https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2026 Rémy Degenne: file `Statlib/Divergence/JensenShannon/Hellinger.lean`
by Rémy Degenne.

## References

* H.-C. Cheng, C. Hirche, C. Rouzé, *Sample complexity of locally differentially private quantum
  hypothesis testing*, arXiv:2406.18658, Lemma 3.7 and Corollary 3.8, for the comparison with
  Hellinger divergences.
-/

public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {α : ℝ≥0} {μ ν : Measure X}

/-- The pointwise form of `jensenShannonFun_le` on pairs of densities `u`, `v` with
`α u + (1 - α) v = 1`, for `v > 0`: take `x = u / v` and multiply by `v`. -/
private lemma mul_mul_log_add_le_mul_sub_rpow_of_pos {a b u v : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hu : 0 ≤ u) (hv : 0 < v) (h : a * u + (1 - a) * v = 1) :
    a * (u * log u) + (1 - a) * (v * log v) ≤
      (1 - a) ^ (1 - b) * a ^ b / (b ^ (1 - b) * (1 - b) ^ b) *
        (b * u + (1 - b) * v - u ^ b * v ^ (1 - b)) := by
  have hx := mul_le_mul_of_nonneg_left
    (jensenShannonFun_le ha0.le ha1.le hb0 hb1 (div_nonneg hu hv.le)) hv.le
  have hsum : a * (u / v) + (1 - a) = v⁻¹ := by
    field_simp
    linarith
  have hlog := mul_log_div u hv.ne'
  have hrpow : v * (u / v) ^ b = u ^ b * v ^ (1 - b) := by
    rw [div_eq_inv_mul, mul_inv_mul_rpow_eq_rpow_one_sub_mul_rpow b hv, mul_comm]
  calc a * (u * log u) + (1 - a) * (v * log v) = v * jensenShannonFun a (u / v) := by
        rw [jensenShannonFun_def, hsum, log_inv]
        have hvv : v * v⁻¹ = 1 := mul_inv_cancel₀ hv.ne'
        have huv : v * (u / v * log (u / v)) = u * log (u / v) := by field_simp
        linear_combination -log v * hvv - a * huv - a * hlog + log v * h
    _ ≤ _ := hx
    _ = _ := by
        have huv : v * (u / v) = u := mul_div_cancel₀ u hv.ne'
        rw [← hrpow]
        linear_combination (1 - a) ^ (1 - b) * a ^ b / (b ^ (1 - b) * (1 - b) ^ b) * b * huv

/-- The pointwise form of `jensenShannonFun_le` on pairs of nonnegative densities `u`, `v` with
`α u + (1 - α) v = 1`. -/
private lemma mul_mul_log_add_le_mul_sub_rpow {a b u v : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : a * u + (1 - a) * v = 1) :
    a * (u * log u) + (1 - a) * (v * log v) ≤
      (1 - a) ^ (1 - b) * a ^ b / (b ^ (1 - b) * (1 - b) ^ b) *
        (b * u + (1 - b) * v - u ^ b * v ^ (1 - b)) := by
  rcases hv.eq_or_lt with rfl | hv
  · -- If `v = 0` then `u > 0`; exchange `u` and `v`, `a` and `1 - a`, `b` and `1 - b`.
    have hu : 0 < u := hu.lt_of_ne' (by rintro rfl; simp at h)
    have := mul_mul_log_add_le_mul_sub_rpow_of_pos (sub_pos.2 ha1) (sub_lt_self 1 ha0)
      (sub_pos.2 hb1) (sub_lt_self 1 hb0) le_rfl hu (by linarith)
    simp only [sub_sub_cancel] at this
    convert this using 1
    · ring
    · ring
  · exact mul_mul_log_add_le_mul_sub_rpow_of_pos ha0 ha1 hb0 hb1 hu hv h

/-- The pointwise comparison `mul_mul_log_add_le_mul_sub_rpow` for finite densities in `ℝ≥0∞`. -/
private lemma ofReal_mul_mul_log_add_add_le {a b : ℝ} {u v : ℝ≥0∞} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hu : u ≠ ∞) (hv : v ≠ ∞)
    (h : a * u.toReal + (1 - a) * v.toReal = 1)
    (h0 : 0 ≤ a * (u.toReal * log u.toReal) + (1 - a) * (v.toReal * log v.toReal)) :
    ENNReal.ofReal (a * (u.toReal * log u.toReal) + (1 - a) * (v.toReal * log v.toReal)) +
        ENNReal.ofReal ((1 - a) ^ (1 - b) * a ^ b / (b ^ (1 - b) * (1 - b) ^ b)) *
          (u ^ b * v ^ (1 - b)) ≤
      ENNReal.ofReal ((1 - a) ^ (1 - b) * a ^ b / (b ^ (1 - b) * (1 - b) ^ b)) *
        (ENNReal.ofReal b * u + ENNReal.ofReal (1 - b) * v) := by
  have hle := mul_mul_log_add_le_mul_sub_rpow ha0 ha1 hb0 hb1 ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg h
  have : 0 < 1 - a := sub_pos.2 ha1
  have h1b : 0 < 1 - b := sub_pos.2 hb1
  have hC : 0 ≤ (1 - a) ^ (1 - b) * a ^ b / (b ^ (1 - b) * (1 - b) ^ b) := by positivity
  have hub : u ^ b ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hb0.le hu
  have hvb : v ^ (1 - b) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg h1b.le hv
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv), ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal hb0.le, ENNReal.toReal_ofReal h1b.le]
  linarith

/-- **Comparison of the Jensen–Shannon divergence with a Hellinger integral.** For finite measures,
a weight `α ≤ 1` and an order `β ∈ (0, 1)`, let
`C = (1 - α) ^ (1 - β) α ^ β / (β ^ (1 - β) (1 - β) ^ β)`. Then
`JS_α(μ, ν) + C H_β(μ, ν) ≤ C (β μ(X) + (1 - β) ν(X))`. For probability measures the right-hand side
is `C`, and the bound reads `JS_α(μ, ν) ≤ C (1 - H_β(μ, ν))`. -/
theorem jensenShannon_add_mul_hellingerIntegral_le (hα : α ≤ 1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    jensenShannon α μ ν +
        ENNReal.ofReal ((1 - α) ^ (1 - β) * α ^ β / (β ^ (1 - β) * (1 - β) ^ β)) *
          hellingerIntegral β μ ν ≤
      ENNReal.ofReal ((1 - α) ^ (1 - β) * α ^ β / (β ^ (1 - β) * (1 - β) ^ β)) *
        (ENNReal.ofReal β * μ univ + ENNReal.ofReal (1 - β) * ν univ) := by
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  rcases eq_zero_or_pos α with rfl | hα0
  · simp [zero_rpow hβ0.ne']
  rcases hα.eq_or_lt with rfl | hα1
  · simp [zero_rpow h1β.ne']
  have h0 : 0 < (α : ℝ) := by exact_mod_cast hα0
  have h1 : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hμ := Measure.absolutelyContinuous_smul_add_smul_left hα0.ne' (1 - α) μ ν
  have hν := Measure.absolutelyContinuous_smul_add_smul_right α (tsub_pos_of_lt hα1).ne' μ ν
  have hsum := Measure.mul_toReal_rnDeriv_add_mul_toReal_rnDeriv_eq_one μ ν α (1 - α)
  rw [NNReal.coe_sub hα, NNReal.coe_one] at hsum
  have hnonneg := ae_nonneg_jensenShannon_integrand hα μ ν
  rw [jensenShannon_eq_lintegral hα, hellingerIntegral_eq_lintegral hμ hν]
  set ξ := α • μ + (1 - α) • ν
  set C : ℝ := (1 - α) ^ (1 - β) * α ^ β / (β ^ (1 - β) * (1 - β) ^ β)
  have hHm : Measurable fun x ↦ μ.rnDeriv ξ x ^ β * ν.rnDeriv ξ x ^ (1 - β) := by fun_prop
  have hmass : ENNReal.ofReal β * μ univ + ENNReal.ofReal (1 - β) * ν univ =
      ∫⁻ x, (ENNReal.ofReal β * μ.rnDeriv ξ x + ENNReal.ofReal (1 - β) * ν.rnDeriv ξ x) ∂ξ := by
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (μ.measurable_rnDeriv ξ),
      lintegral_const_mul _ (ν.measurable_rnDeriv ξ), Measure.lintegral_rnDeriv hμ,
      Measure.lintegral_rnDeriv hν]
  rw [hmass, ← lintegral_const_mul _ hHm, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_add_right _ (hHm.const_mul _)]
  refine lintegral_mono_ae ?_
  filter_upwards [hsum, hnonneg, μ.rnDeriv_lt_top ξ, ν.rnDeriv_lt_top ξ] with x hx h0x hμx hνx
  exact ofReal_mul_mul_log_add_add_le h0 h1 hβ0 hβ1 hμx.ne hνx.ne hx h0x

/-- The case `β = 1 - α` of `jensenShannon_add_mul_hellingerIntegral_le`, in which the constant is
`1`. For probability measures it reads `JS_α(μ, ν) ≤ 1 - H_{1-α}(μ, ν)`. -/
theorem jensenShannon_add_hellingerIntegral_one_sub_le (hα : α ≤ 1) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    jensenShannon α μ ν + hellingerIntegral (1 - α) μ ν ≤
      (1 - α : ℝ≥0) * μ univ + α * ν univ := by
  rcases eq_zero_or_pos α with rfl | hα0
  · simp
  rcases hα.eq_or_lt with rfl | hα1
  · simp
  have h0 : 0 < (α : ℝ) := by exact_mod_cast hα0
  have h1 : 0 < (1 - α : ℝ) := sub_pos.2 (by exact_mod_cast hα1)
  have h := jensenShannon_add_mul_hellingerIntegral_le hα1.le h1 (sub_lt_self 1 h0) μ ν
  rw [sub_sub_cancel, div_self (by positivity), ENNReal.ofReal_one, one_mul, one_mul,
    ENNReal.ofReal_coe_nnreal] at h
  rwa [← ENNReal.ofReal_coe_nnreal (p := 1 - α), NNReal.coe_sub hα1.le, NNReal.coe_one]

/-- The Jensen–Shannon divergence of weight `α` of two probability measures is at most
`√(α (1 - α))` times their squared Hellinger distance. For `α = 1 / 2` the factor is `1 / 2`. -/
theorem jensenShannon_le_sqrt_mul_sqHellinger (hα : α ≤ 1) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    jensenShannon α μ ν ≤ ENNReal.ofReal (√(α * (1 - α)) * sqHellinger μ ν) := by
  have h := jensenShannon_add_mul_hellingerIntegral_le hα (β := 1 / 2) (by norm_num) (by norm_num)
    μ ν
  have hC : (1 - α : ℝ) ^ (1 - 1 / 2 : ℝ) * (α : ℝ) ^ (1 / 2 : ℝ) /
      ((1 / 2 : ℝ) ^ (1 - 1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) ^ (1 / 2 : ℝ)) = 2 * √(α * (1 - α)) := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← sqrt_eq_rpow, ← sqrt_eq_rpow, ← sqrt_eq_rpow,
      mul_self_sqrt (by norm_num), sqrt_mul α.coe_nonneg]
    ring
  have hone : ENNReal.ofReal (1 / 2) * μ univ + ENNReal.ofReal (1 - 1 / 2) * ν univ = 1 := by
    rw [measure_univ, measure_univ, mul_one, mul_one, add_comm,
      ofReal_sub_add_ofReal (by norm_num) (by norm_num), ENNReal.ofReal_one]
  rw [hC, hone, mul_one, hellingerIntegral_one_half, ← ENNReal.ofReal_mul (by positivity)] at h
  refine (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top h).trans_eq ?_
  rw [← ENNReal.ofReal_sub _ (mul_nonneg (by positivity) (hellingerAffinity_nonneg μ ν)),
    sqHellinger_def]
  ring_nf

end TauCeti
