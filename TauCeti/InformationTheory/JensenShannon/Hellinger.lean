/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import TauCeti.InformationTheory.Hellinger.Basic
public import TauCeti.InformationTheory.JensenShannon.Basic
import TauCeti.InformationTheory.JensenShannon.Fun
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv

/-!
# Upper bounds on the Jensen–Shannon divergence

This file bounds the Jensen–Shannon divergence of two finite measures by the binary entropy of the
weight and by Hellinger integrals.

Let `ξ = α μ + (1 - α) ν` be the mixture and `u`, `v` the densities of `μ` and `ν` with respect
to `ξ`, so that `α u + (1 - α) v = 1` almost everywhere. Then
`JS_α(μ, ν) = ∫ (α u log u + (1 - α) v log v) dξ`, and both bounds are pointwise. For `0 < α < 1`,
since `u ≤ 1 / α` and `v ≤ 1 / (1 - α)`, the integrand is at most
`α u log (1 / α) + (1 - α) v log (1 / (1 - α))`. For probability measures this gives the binary
entropy, which is attained exactly when the measures are mutually singular. For an order
`β ∈ (0, 1)`, the integrand is at most a constant times `β u + (1 - β) v - u ^ β v ^ (1 - β)`, by
`TauCeti.jensenShannonFun_le`, and the integral of the last term is the Hellinger integral.

## Main results

* `TauCeti.jensenShannon_eq_lintegral`: the integral formula.
* `TauCeti.jensenShannon_le_binEntropy`: `JS_α(μ, ν) ≤ h(α)` for probability measures, with `h` the
  binary entropy, and `TauCeti.jensenShannon_eq_binEntropy_iff`: for `0 < α < 1`, equality holds
  exactly when the measures are mutually singular.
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

* J. Lin, *Divergence measures based on the Shannon entropy*, IEEE Transactions on Information
  Theory 37 (1991), 145–151, for the bound by the entropy of the weight.
* H.-C. Cheng, C. Hirche, C. Rouzé, *Sample complexity of locally differentially private quantum
  hypothesis testing*, arXiv:2406.18658, Lemma 3.7 and Corollary 3.8, for the comparison with
  Hellinger divergences.
-/

public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {α : ℝ≥0} {μ ν : Measure X}

/-! ### The integral formula -/

/-- The densities `u`, `v` of `μ`, `ν` with respect to their mixture `α μ + (1 - α) ν` satisfy
`α u + (1 - α) v = 1` almost everywhere. -/
private lemma mul_toReal_rnDeriv_add_eq_one (hα : α ≤ 1) (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    ∀ᵐ x ∂(α • μ + (1 - α) • ν), (α : ℝ) * (μ.rnDeriv (α • μ + (1 - α) • ν) x).toReal +
      (1 - α) * (ν.rnDeriv (α • μ + (1 - α) • ν) x).toReal = 1 := by
  set ξ := α • μ + (1 - α) • ν with hξ
  filter_upwards [ξ.rnDeriv_self, Measure.rnDeriv_add' (α • μ) ((1 - α) • ν) ξ,
    Measure.rnDeriv_smul_left' μ ξ α, Measure.rnDeriv_smul_left' ν ξ (1 - α),
    μ.rnDeriv_lt_top ξ, ν.rnDeriv_lt_top ξ] with x h1 hadd hμ hν hμt hνt
  rw [← hξ, h1, Pi.add_apply, hμ, hν] at hadd
  have h := congrArg ENNReal.toReal hadd
  simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sub hα] at h
  simpa using h.symm

private lemma absolutelyContinuous_mixture_left (hα : 0 < α) (μ ν : Measure X) :
    μ ≪ α • μ + (1 - α) • ν :=
  (Measure.AbsolutelyContinuous.rfl.smul_right (ENNReal.coe_ne_zero.2 hα.ne')).add_right _

private lemma absolutelyContinuous_mixture_right (hα : α < 1) (μ ν : Measure X) :
    ν ≪ α • μ + (1 - α) • ν := by
  rw [add_comm]
  exact (Measure.AbsolutelyContinuous.rfl.smul_right
    (ENNReal.coe_ne_zero.2 (tsub_pos_of_lt hα).ne')).add_right _

/-- The Jensen–Shannon divergence as an integral over the mixture `ξ = α μ + (1 - α) ν`: with `u`
and `v` the densities of `μ` and `ν` with respect to `ξ`, it is
`∫ (α u log u + (1 - α) v log v) dξ`. The integrand is nonnegative almost everywhere. -/
theorem jensenShannon_eq_lintegral (hα : α ≤ 1) (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    jensenShannon α μ ν = ∫⁻ x, ENNReal.ofReal
      (α * ((μ.rnDeriv (α • μ + (1 - α) • ν) x).toReal *
          log (μ.rnDeriv (α • μ + (1 - α) • ν) x).toReal) +
        (1 - α) * ((ν.rnDeriv (α • μ + (1 - α) • ν) x).toReal *
          log (ν.rnDeriv (α • μ + (1 - α) • ν) x).toReal)) ∂(α • μ + (1 - α) • ν) := by
  set ξ := α • μ + (1 - α) • ν with hξ
  have hα1 : 0 ≤ (1 - α : ℝ) := sub_nonneg.2 (by exact_mod_cast hα)
  have hmeas (ρ : Measure X) : Measurable fun x ↦ klFun (ρ.rnDeriv ξ x).toReal :=
    measurable_klFun.comp (ρ.measurable_rnDeriv ξ).ennreal_toReal
  -- A measure `ρ` with `c • ρ ≤ ξ` satisfies `ρ ≪ ξ` unless `c = 0`.
  have key (c : ℝ≥0) (ρ : Measure X) [IsFiniteMeasure ρ] (h : c • ρ ≤ ξ) :
      c * klDiv ρ ξ = ∫⁻ x, ENNReal.ofReal (c * klFun (ρ.rnDeriv ξ x).toReal) ∂ξ := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have hac : ρ ≪ ξ := (Measure.AbsolutelyContinuous.rfl.smul_right
      (ENNReal.coe_ne_zero.2 hc)).trans (Measure.absolutelyContinuous_of_le h)
    rw [klDiv_eq_lintegral_klFun_of_ac hac,
      ← lintegral_const_mul _ (hmeas ρ).ennreal_ofReal]
    simp_rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [jensenShannon_def, ← hξ, key α μ (Measure.le_add_right le_rfl),
    key (1 - α) ν (Measure.le_add_left le_rfl),
    ← lintegral_add_left ((hmeas μ).const_mul _).ennreal_ofReal]
  refine lintegral_congr_ae ?_
  filter_upwards [mul_toReal_rnDeriv_add_eq_one hα μ ν] with x hx
  rw [← hξ] at hx
  rw [NNReal.coe_sub hα, NNReal.coe_one,
    ← ENNReal.ofReal_add (mul_nonneg α.coe_nonneg (klFun_nonneg ENNReal.toReal_nonneg))
      (mul_nonneg hα1 (klFun_nonneg ENNReal.toReal_nonneg)), klFun_apply, klFun_apply]
  congr 1
  linear_combination -hx

/-- If `α u + (1 - α) v = 1` for nonnegative `u`, `v`, then `α u log u + (1 - α) v log v` is
nonnegative. -/
private lemma mul_mul_log_add_nonneg {a u v : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (h : a * u + (1 - a) * v = 1) :
    0 ≤ a * (u * log u) + (1 - a) * (v * log v) := by
  have := add_nonneg (mul_nonneg ha0 (klFun_nonneg hu))
    (mul_nonneg (sub_nonneg.2 ha1) (klFun_nonneg hv))
  rw [klFun_apply, klFun_apply] at this
  linarith

/-! ### The bound by the binary entropy -/

/-- If `c > 0` and `0 ≤ c t ≤ 1`, then `c t log t ≤ c t log c⁻¹`, and equality holds exactly if
`t = 0` or `c t = 1`. -/
private lemma mul_mul_log_le {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (h : c * t ≤ 1) :
    c * (t * log t) ≤ c * t * log c⁻¹ ∧
      (c * (t * log t) = c * t * log c⁻¹ ↔ t = 0 ∨ c * t = 1) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hle : t ≤ c⁻¹ := by rwa [← one_div, le_div_iff₀' hc]
  rw [← mul_assoc]
  refine ⟨mul_le_mul_of_nonneg_left (log_le_log ht hle) (by positivity), ?_⟩
  rw [mul_right_inj' (by positivity), log_injOn_pos.eq_iff ht (inv_pos.2 hc), or_iff_right ht.ne',
    ← one_div, eq_div_iff hc.ne', mul_comm]

/-- For `0 < α < 1` and nonnegative `u`, `v` with `α u + (1 - α) v = 1`, the entropy bound
`α u log u + (1 - α) v log v ≤ α u log α⁻¹ + (1 - α) v log (1 - α)⁻¹`. Equality holds exactly if
`u = 0` or `v = 0`. -/
private lemma mul_mul_log_add_le {a u v : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (h : a * u + (1 - a) * v = 1) :
    a * (u * log u) + (1 - a) * (v * log v) ≤ a * u * log a⁻¹ + (1 - a) * v * log (1 - a)⁻¹ ∧
      (a * (u * log u) + (1 - a) * (v * log v) = a * u * log a⁻¹ + (1 - a) * v * log (1 - a)⁻¹ ↔
        u = 0 ∨ v = 0) := by
  have h1 : 0 < 1 - a := sub_pos.2 ha1
  have hau := mul_nonneg ha0.le hu
  have hav := mul_nonneg h1.le hv
  obtain ⟨hu1, hu2⟩ := mul_mul_log_le ha0 hu (by linarith)
  obtain ⟨hv1, hv2⟩ := mul_mul_log_le h1 hv (by linarith)
  refine ⟨add_le_add hu1 hv1, ?_⟩
  rw [add_eq_add_iff_eq_and_eq hu1 hv1, hu2, hv2]
  have hu3 : a * u = 1 ↔ v = 0 := by
    rw [← h, left_eq_add, mul_eq_zero, or_iff_right h1.ne']
  have hv3 : (1 - a) * v = 1 ↔ u = 0 := by
    rw [show (1 - a) * v = 1 - a * u by linarith, sub_eq_self, mul_eq_zero, or_iff_right ha0.ne']
  tauto

/-- The integral over the mixture `α μ + (1 - α) ν` of `α u log α⁻¹ + (1 - α) v log (1 - α)⁻¹`, with
`u` and `v` the densities of `μ` and `ν`, is the binary entropy of `α` for probability measures. -/
private lemma lintegral_mul_log_inv_eq_binEntropy (hα0 : 0 < α) (hα1 : α < 1) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∫⁻ x, ENNReal.ofReal
      (α * (μ.rnDeriv (α • μ + (1 - α) • ν) x).toReal * log (α : ℝ)⁻¹ +
        (1 - α) * (ν.rnDeriv (α • μ + (1 - α) • ν) x).toReal * log (1 - α : ℝ)⁻¹)
          ∂(α • μ + (1 - α) • ν) = ENNReal.ofReal (binEntropy α) := by
  have h0 : 0 < (α : ℝ) := by exact_mod_cast hα0
  have h1 : 0 < (1 - α : ℝ) := sub_pos.2 (by exact_mod_cast hα1)
  have hμ : μ ≪ α • μ + (1 - α) • ν := absolutelyContinuous_mixture_left hα0 μ ν
  have hν : ν ≪ α • μ + (1 - α) • ν := absolutelyContinuous_mixture_right hα1 μ ν
  set ξ := α • μ + (1 - α) • ν
  have hlog : 0 ≤ log (α : ℝ)⁻¹ := log_nonneg ((one_le_inv₀ h0).2 (by linarith))
  have hlog' : 0 ≤ log (1 - α : ℝ)⁻¹ := log_nonneg ((one_le_inv₀ h1).2 (by linarith))
  have hint (ρ : Measure X) [IsFiniteMeasure ρ] (c d : ℝ) :
      Integrable (fun x ↦ c * (ρ.rnDeriv ξ x).toReal * d) ξ :=
    (Measure.integrable_toReal_rnDeriv.const_mul c).mul_const d
  refine (ofReal_integral_eq_lintegral_ofReal ((hint μ _ _).add (hint ν _ _))
    (.of_forall fun x ↦ by dsimp only [Pi.zero_apply, Pi.add_apply]; positivity)).symm.trans ?_
  rw [integral_add' (hint μ _ _) (hint ν _ _), integral_mul_const, integral_mul_const,
    integral_const_mul, integral_const_mul, Measure.integral_toReal_rnDeriv hμ,
    Measure.integral_toReal_rnDeriv hν, probReal_univ, probReal_univ, mul_one, mul_one,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_eq_neg]
  simp only [log_inv, mul_neg]

/-- The Jensen–Shannon divergence of weight `α` of two probability measures is at most the binary
entropy of `α`, hence at most `log 2`. -/
theorem jensenShannon_le_binEntropy (hα : α ≤ 1) (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : jensenShannon α μ ν ≤ ENNReal.ofReal (binEntropy α) := by
  rcases eq_zero_or_pos α with rfl | hα0
  · simp
  rcases hα.eq_or_lt with rfl | hα1
  · simp
  rw [jensenShannon_eq_lintegral hα, ← lintegral_mul_log_inv_eq_binEntropy hα0 hα1 μ ν]
  refine lintegral_mono_ae ?_
  filter_upwards [mul_toReal_rnDeriv_add_eq_one hα μ ν] with x hx
  exact ENNReal.ofReal_le_ofReal (mul_mul_log_add_le (by exact_mod_cast hα0)
    (by exact_mod_cast hα1) ENNReal.toReal_nonneg ENNReal.toReal_nonneg hx).1

/-- For `0 < α < 1`, the Jensen–Shannon divergence of two probability measures is equal to its
upper bound, the binary entropy of `α`, exactly when the measures are mutually singular. -/
theorem jensenShannon_eq_binEntropy_iff (hα0 : 0 < α) (hα1 : α < 1) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    jensenShannon α μ ν = ENNReal.ofReal (binEntropy α) ↔ μ ⟂ₘ ν := by
  have h0 : 0 < (α : ℝ) := by exact_mod_cast hα0
  have h1 : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hfin := jensenShannon_ne_top α μ ν
  rw [jensenShannon_eq_lintegral hα1.le] at hfin
  rw [Measure.mutuallySingular_iff_ae_rnDeriv_eq_zero_or (absolutelyContinuous_mixture_left hα0 μ ν)
    (absolutelyContinuous_mixture_right hα1 μ ν), jensenShannon_eq_lintegral hα1.le,
    ← lintegral_mul_log_inv_eq_binEntropy hα0 hα1 μ ν]
  have hsum := mul_toReal_rnDeriv_add_eq_one hα1.le μ ν
  set ξ := α • μ + (1 - α) • ν
  refine (lintegral_eq_iff_ae_eq_of_ae_le hfin (by fun_prop)
    (hsum.mono fun x hx ↦ ENNReal.ofReal_le_ofReal
      (mul_mul_log_add_le h0 h1 ENNReal.toReal_nonneg ENNReal.toReal_nonneg hx).1)).trans
    (Filter.eventually_congr ?_)
  filter_upwards [hsum, μ.rnDeriv_lt_top ξ, ν.rnDeriv_lt_top ξ] with x hx hμ hν
  have hle := mul_mul_log_add_le h0 h1 ENNReal.toReal_nonneg ENNReal.toReal_nonneg hx
  have hnonneg := mul_mul_log_add_nonneg h0.le h1.le ENNReal.toReal_nonneg ENNReal.toReal_nonneg hx
  rw [ENNReal.ofReal_eq_ofReal_iff hnonneg (hnonneg.trans hle.1), hle.2,
    ENNReal.toReal_eq_zero_iff, ENNReal.toReal_eq_zero_iff, or_iff_left hμ.ne, or_iff_left hν.ne]

/-! ### The bound by Hellinger integrals -/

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
  have hlog : u * log (u / v) = u * log u - u * log v := by
    rcases hu.eq_or_lt with rfl | hu
    · simp
    · rw [log_div hu.ne' hv.ne', mul_sub]
  have hrpow : v * (u / v) ^ b = u ^ b * v ^ (1 - b) := by
    rw [div_rpow hu hv.le, rpow_sub hv, rpow_one]
    ring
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
  have hμ := absolutelyContinuous_mixture_left hα0 μ ν
  have hν := absolutelyContinuous_mixture_right hα1 μ ν
  have hsum := mul_toReal_rnDeriv_add_eq_one hα μ ν
  rw [jensenShannon_eq_lintegral hα, hellingerIntegral_eq_lintegral hμ hν]
  set ξ := α • μ + (1 - α) • ν
  set C : ℝ := (1 - α) ^ (1 - β) * α ^ β / (β ^ (1 - β) * (1 - β) ^ β) with hC
  have hC0 : 0 ≤ C := by have := sub_pos.2 h1; positivity
  have hHm : Measurable fun x ↦ μ.rnDeriv ξ x ^ β * ν.rnDeriv ξ x ^ (1 - β) := by fun_prop
  rw [← Measure.lintegral_rnDeriv hμ, ← Measure.lintegral_rnDeriv hν,
    ← lintegral_const_mul _ (μ.measurable_rnDeriv ξ),
    ← lintegral_const_mul _ (ν.measurable_rnDeriv ξ),
    ← lintegral_add_left ((μ.measurable_rnDeriv ξ).const_mul _), ← lintegral_const_mul _ hHm,
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_add_right _ (hHm.const_mul _)]
  refine lintegral_mono_ae ?_
  filter_upwards [hsum, μ.rnDeriv_lt_top ξ, ν.rnDeriv_lt_top ξ] with x hx hμx hνx
  have hnonneg := mul_mul_log_add_nonneg h0.le h1.le ENNReal.toReal_nonneg ENNReal.toReal_nonneg hx
  have hle := mul_mul_log_add_le_mul_sub_rpow h0 h1 hβ0 hβ1 ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg hx
  rw [← hC] at hle
  generalize μ.rnDeriv ξ x = u at *
  generalize ν.rnDeriv ξ x = v at *
  lift u to ℝ≥0 using hμx.ne
  lift v to ℝ≥0 using hνx.ne
  simp only [ENNReal.coe_toReal] at *
  rw [← ENNReal.ofReal_coe_nnreal (p := u), ← ENNReal.ofReal_coe_nnreal (p := v),
    ENNReal.ofReal_rpow_of_nonneg u.coe_nonneg hβ0.le,
    ENNReal.ofReal_rpow_of_nonneg v.coe_nonneg h1β.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add hnonneg (by positivity),
    ← ENNReal.ofReal_mul hβ0.le, ← ENNReal.ofReal_mul h1β.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC0]
  exact ENNReal.ofReal_le_ofReal (by linarith)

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
    rw [measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add (by norm_num)
      (by norm_num)]
    norm_num
  rw [hC, hone, mul_one, hellingerIntegral_one_half, ← ENNReal.ofReal_mul (by positivity)] at h
  refine (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top h).trans_eq ?_
  rw [← ENNReal.ofReal_sub _ (mul_nonneg (by positivity) (hellingerAffinity_nonneg μ ν)),
    sqHellinger_def]
  ring_nf

end TauCeti
