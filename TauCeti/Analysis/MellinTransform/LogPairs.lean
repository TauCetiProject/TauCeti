/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.Deriv
import TauCeti.Analysis.MellinTransform.PowerLog
import TauCeti.Analysis.MellinTransform.Series
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Integral
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.HalfLineRational

/-!
# Mellin pairs with logarithms and a principal value

Three classical Mellin pairs whose transforms are trigonometric:

* `1 / (1 - x) ↦ π cot(π s)` for `0 < Re s < 1`, as a Cauchy principal value at `x = 1`;
* `log (1 + x) ↦ π / (s sin(π s))` for `-1 < Re s < 0`;
* `log |1 - x| ↦ π cot(π s) / s` for `-1 < Re s < 0`.

The last two integrals converge absolutely. The first and the third come from digamma values on the
two sides of `x = 1`, which the reflection formula `ψ(1 - s) - ψ(s) = π cot(π s)` combines.

## Main results

* `TauCeti.tendsto_mellin_inv_one_sub_pv`: the principal-value pair of `1 / (1 - x)`.
* `TauCeti.hasMellin_log_one_add`: the pair of `log (1 + x)`.
* `TauCeti.hasMellin_indicator_Ioc_log_pow`: the pair of `(log x) ^ k` restricted to `(0, 1]`,
  `(-1) ^ k * k! / s ^ (k + 1)` for `Re s > 0`.
* `TauCeti.hasMellin_indicator_Ioc_log_one_sub`: the pair of `log (1 - x)` restricted to `(0, 1]`,
  `-(ψ(s + 1) + γ) / s` for `Re s > -1` and `s ≠ 0`.
* `TauCeti.hasMellin_log_abs_one_sub`: the pair of `log |1 - x|`.

## References

* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, p. 92.
* [NIST Digital Library of Mathematical Functions, Table 1.14.5](https://dlmf.nist.gov/1.14.T5).

The first two pairs are also proved, by other arguments, in B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `DLMF/AlgebraicAnalytic/Transforms/MellinTable.lean`.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-! ### The principal value of `1 / (1 - x)` -/

/-- The part of the truncated integral over `(0, 1 - ε)`, with its logarithmic divergence split
off. -/
private theorem setIntegral_Ioo_cpow_div_one_sub {s : ℂ} (hs : 0 < s.re) {ε : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) / (1 - x)) (Ioo 0 (1 - ε)) ∧
      ∫ x in Ioo 0 (1 - ε), (x : ℂ) ^ (s - 1) / (1 - x) =
        -(∫ x in (0 : ℝ)..(1 - ε), (1 - (x : ℂ) ^ (s - 1)) / (1 - x)) - Real.log ε := by
  have hle : 0 ≤ 1 - ε := by linarith
  have h₁ : IntervalIntegrable (fun x : ℝ => (1 - (x : ℂ) ^ (s - 1)) / (1 - x)) volume 0 (1 - ε) :=
    (intervalIntegrable_one_sub_cpow_div_one_sub hs).mono_set (by
      rw [uIcc_of_le hle, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right (by linarith))
  have h₂ : IntervalIntegrable (fun x : ℝ => (((1 - x)⁻¹ : ℝ) : ℂ)) volume 0 (1 - ε) := by
    refine (continuous_ofReal.comp_continuousOn
      (ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_)).intervalIntegrable
    rw [uIcc_of_le hle] at hx
    linarith [hx.2]
  have hv : ∫ x in (0 : ℝ)..(1 - ε), (1 - x)⁻¹ = -Real.log ε := by
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹), sub_sub_cancel, sub_zero,
      integral_inv_of_pos hε one_pos, one_div, Real.log_inv]
  have heq : (fun x : ℝ => (x : ℂ) ^ (s - 1) / (1 - x)) =
      fun x : ℝ => -((1 - (x : ℂ) ^ (s - 1)) / (1 - x)) + ((1 - x)⁻¹ : ℝ) := by
    funext x
    push_cast
    ring
  have h₃ : IntervalIntegrable (fun x : ℝ => -((1 - (x : ℂ) ^ (s - 1)) / (1 - x))) volume 0
      (1 - ε) := h₁.neg
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le hle, ← intervalIntegral.integral_of_le hle, heq]
  refine ⟨h₃.add h₂, ?_⟩
  rw [intervalIntegral.integral_add h₃ h₂, intervalIntegral.integral_neg,
    intervalIntegral.integral_ofReal, hv, ofReal_neg, ← sub_eq_add_neg]

/-- The part of the truncated integral over `(1 + ε, ∞)`, with its logarithmic divergence split
off. -/
private theorem setIntegral_Ioi_cpow_div_one_sub {s : ℂ} (hs : s.re < 1) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) / (1 - x)) (Ioi (1 + ε)) ∧
      ∫ x in Ioi (1 + ε), (x : ℂ) ^ (s - 1) / (1 - x) =
        (∫ x in Ioi (1 + ε), ((x : ℂ)⁻¹ - (x : ℂ) ^ (-(1 - s))) / ((x : ℂ) - 1)) -
          (Real.log (1 + ε) - Real.log ε) := by
  have h₁ := (integrableOn_inv_sub_cpow_neg_div_sub_one (s := 1 - s) (by simpa using hs)).mono_set
    (Ioi_subset_Ioi (by linarith : (1 : ℝ) ≤ 1 + ε))
  have h₂ : IntegrableOn (fun x : ℝ => (((1 - x)⁻¹ * (0 + x)⁻¹ : ℝ) : ℂ)) (Ioi (1 + ε)) :=
    (integrableOn_Ioi_inv_sub_mul_inv_add (by linarith) (by linarith)).ofReal
  have hv := integral_Ioi_inv_sub_mul_inv_add (b := 0) (x := 1) (a := 1 + ε)
    (by norm_num) (by linarith) (by linarith)
  have heq : (fun x : ℝ => (x : ℂ) ^ (s - 1) / (1 - x)) =
      fun x : ℝ => ((x : ℂ)⁻¹ - (x : ℂ) ^ (-(1 - s))) / ((x : ℂ) - 1) +
        (((1 - x)⁻¹ * (0 + x)⁻¹ : ℝ) : ℂ) := by
    funext x
    have h : (x : ℂ) - 1 = -(1 - x) := (neg_sub _ _).symm
    simp only [neg_sub (1 : ℂ) s, zero_add, h, div_neg]
    push_cast
    ring
  rw [heq]
  refine ⟨h₁.add h₂, ?_⟩
  rw [integral_add h₁ h₂, integral_complex_ofReal, hv]
  simp [Real.log_neg_eq_log, sub_eq_add_neg]

/-- The truncated principal-value integral as a difference of two truncated digamma integrals, up to
`log (1 + ε)`: the terms `log ε` cancel. -/
private theorem setIntegral_sdiff_Icc_cpow_div_one_sub {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∫ x in Ioi 0 \ Icc (1 - ε) (1 + ε), (x : ℂ) ^ (s - 1) / (1 - x) =
      (∫ x in Ioi (1 + ε), ((x : ℂ)⁻¹ - (x : ℂ) ^ (-(1 - s))) / ((x : ℂ) - 1)) -
        (∫ x in (0 : ℝ)..(1 - ε), (1 - (x : ℂ) ^ (s - 1)) / (1 - x)) - Real.log (1 + ε) := by
  have hset : Ioi 0 \ Icc (1 - ε) (1 + ε) = Ioo 0 (1 - ε) ∪ Ioi (1 + ε) := by
    ext x
    simp only [Set.mem_sdiff, mem_Ioi, mem_Icc, mem_union, mem_Ioo, not_and_or, not_le]
    grind
  have hdisj : Disjoint (Ioo 0 (1 - ε)) (Ioi (1 + ε)) :=
    disjoint_left.2 fun x hx hx' => by linarith [hx.2, mem_Ioi.1 hx']
  obtain ⟨hi₁, h₁⟩ := setIntegral_Ioo_cpow_div_one_sub hs₀ hε hε₁
  obtain ⟨hi₂, h₂⟩ := setIntegral_Ioi_cpow_div_one_sub hs₁ hε
  rw [hset, setIntegral_union hdisj measurableSet_Ioi hi₁ hi₂, h₁, h₂]
  ring

/-- **The principal-value pair of `1 / (1 - x)`.** For `0 < Re s < 1`, the integral of
`x ^ (s - 1) / (1 - x)` over the half-line without `[1 - ε, 1 + ε]` tends to `π cot(π s)` as
`ε → 0⁺`. -/
theorem tendsto_mellin_inv_one_sub_pv {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    Tendsto (fun ε : ℝ => ∫ x in Ioi 0 \ Icc (1 - ε) (1 + ε), (x : ℂ) ^ (s - 1) / (1 - x))
      (𝓝[>] 0) (𝓝 (π * cos (π * s) / sin (π * s))) := by
  have hs (n : ℤ) : s ≠ n := by
    rintro rfl
    norm_cast at hs₀ hs₁
    omega
  have hl : Tendsto (fun ε : ℝ => ∫ x in (0 : ℝ)..(1 - ε), (1 - (x : ℂ) ^ (s - 1)) / (1 - x))
      (𝓝[>] 0) (𝓝 (digamma s + Real.eulerMascheroniConstant)) := by
    rw [digamma_add_eulerMascheroniConstant_eq_intervalIntegral hs₀]
    refine (intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_one_sub_cpow_div_one_sub hs₀) left_mem_uIcc 1 right_mem_uIcc).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((continuous_const.sub continuous_id).tendsto' 0 1 (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
      rw [uIcc_of_le zero_le_one]
      constructor <;> linarith [hε.1, hε.2]
  have hr : Tendsto (fun ε : ℝ =>
      ∫ x in Ioi (1 + ε), ((x : ℂ)⁻¹ - (x : ℂ) ^ (-(1 - s))) / ((x : ℂ) - 1))
      (𝓝[>] 0) (𝓝 (digamma (1 - s) + Real.eulerMascheroniConstant)) := by
    have hs' : 0 < (1 - s).re := by simpa using hs₁
    rw [digamma_add_eulerMascheroniConstant_eq_integral hs']
    refine ((integrableOn_inv_sub_cpow_neg_div_sub_one
      hs').continuousWithinAt_Ici_primitive_Ioi.tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · exact ((continuous_const.add continuous_id).tendsto' 0 1 (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa using (mem_Ioi.1 hε).le
  have hlog : Tendsto (fun ε : ℝ => (Real.log (1 + ε) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun ε : ℝ => (Real.log (1 + ε) : ℂ)) 0 := by
      refine continuous_ofReal.continuousAt.comp (ContinuousAt.log (by fun_prop) (by norm_num))
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hval : digamma (1 - s) + Real.eulerMascheroniConstant -
      (digamma s + Real.eulerMascheroniConstant) - 0 = π * cos (π * s) / sin (π * s) := by
    rw [digamma_one_sub hs, cot_eq_cos_div_sin]
    ring
  rw [← hval]
  refine ((hr.sub hl).sub hlog).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  exact (setIntegral_sdiff_Icc_cpow_div_one_sub hs₀ hs₁ hε.1 hε.2.le).symm

/-! ### The logarithm of `1 + x` -/

/-- **The Mellin pair of `log (1 + x)`.** For `-1 < Re s < 0` the integral converges absolutely and
`∫₀^∞ x ^ (s - 1) log (1 + x) dx = π / (s sin(π s))`. -/
theorem hasMellin_log_one_add {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 0) :
    HasMellin (fun x : ℝ => (Real.log (1 + x) : ℂ)) s (π / (s * sin (π * s))) := by
  -- `log (1 + x)` is the primitive of `(1 + x)⁻¹`, whose transform is a Beta integral.
  have h := hasMellin_one_add_cpow_neg (s := s + 1) (a := 1) (by simp; linarith)
    (by simpa using hs₁)
  have hx (x : ℝ) (hx : x ∈ Ioi 0) :
      ∫ t in (0 : ℝ)..x, (1 + (t : ℂ)) ^ (-1 : ℂ) = Real.log (1 + x) := by
    have hx₀ : 0 < 1 + x := by linarith [mem_Ioi.1 hx]
    have h₁ (t : ℝ) : (1 + (t : ℂ)) ^ (-1 : ℂ) = ((1 + t)⁻¹ : ℝ) := by
      rw [cpow_neg_one, ofReal_inv, ofReal_add, ofReal_one]
    simp only [h₁]
    rw [intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_add_left (fun t : ℝ => t⁻¹), add_zero,
      integral_inv_of_pos one_pos hx₀, div_one]
  convert (hasMellin_congr hx).1 (hasMellin_integral_zero_left hs₁ h.1) using 1
  rw [h.2, Gamma_one, div_one, Gamma_mul_Gamma_one_sub, mul_add, mul_one, sin_add_pi, div_neg,
    neg_neg, div_div, mul_comm s]

/-! ### Powers of the logarithm on `(0, 1]` -/

/-- **The Mellin pair of `(log x) ^ k` on `(0, 1]`.** For `Re s > 0` the integral converges
absolutely and `∫₀¹ x ^ (s - 1) (log x) ^ k dx = (-1) ^ k * k! / s ^ (k + 1)`. -/
theorem hasMellin_indicator_Ioc_log_pow {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    HasMellin ((Ioc 0 1).indicator fun x : ℝ => (Real.log x : ℂ) ^ k) s
      ((-1) ^ k * k.factorial / s ^ (k + 1)) := by
  have hs' : -1 < (s - 1).re := by simpa using hs
  refine ⟨(mellinConvergent_indicator_iff_of_subset_Ioi measurableSet_Ioc
    Ioc_subset_Ioi_self).2 (integrableOn_cpow_mul_log_pow_Ioc_zero_one hs' k), ?_⟩
  rw [mellin_indicator_of_subset_Ioi _ measurableSet_Ioc Ioc_subset_Ioi_self]
  simpa only [smul_eq_mul, sub_add_cancel] using integral_cpow_mul_log_pow_Ioc_zero_one hs' k

/-! ### The logarithm of `|1 - x|` -/

/-- The `n`-th term `-x ^ (n + 1) / (n + 1)` of the series of `log (1 - x)`, cut off to
`(0, 1]`. -/
private noncomputable def logTerm (n : ℕ) (x : ℝ) : ℂ :=
  -((n : ℂ) + 1)⁻¹ • (Ioc 0 1).indicator (fun x : ℝ => (x : ℂ) ^ ((n : ℂ) + 1)) x

/-- The Mellin transform of the `n`-th logarithmic term, for `Re s > -1`. -/
private theorem hasMellin_logTerm {s : ℂ} (hs : -1 < s.re) (n : ℕ) :
    HasMellin (logTerm n) s (-((n : ℂ) + 1)⁻¹ * (s + 1 + n)⁻¹) := by
  have h := hasMellin_cpow_Ioc ((n : ℂ) + 1) (s := s)
    (by simp; linarith [n.cast_nonneg (α := ℝ)])
  convert hasMellin_const_smul h.1 (-((n : ℂ) + 1)⁻¹) using 1
  · funext x
    rw [logTerm]
  · rw [h.2, smul_eq_mul, one_div, add_assoc, add_comm (1 : ℂ)]

/-- The integral of the norm of the Mellin integrand of the `n`-th logarithmic term, for
`Re s > -1`. -/
private theorem integral_norm_cpow_smul_logTerm {s : ℂ} (hs : -1 < s.re) (n : ℕ) :
    ∫ x : ℝ in Ioi 0, ‖(x : ℂ) ^ (s - 1) • logTerm n x‖ = (n + 1 : ℝ)⁻¹ * (s.re + 1 + n)⁻¹ := by
  have hc : ‖(n : ℂ) + 1‖ = n + 1 := by exact_mod_cast Complex.norm_natCast (n + 1)
  -- The norm of the integrand at `s` is the negative of the integrand at `Re s`.
  rw [← ofReal_inj, ← integral_complex_ofReal]
  trans -mellin (logTerm n) s.re
  · rw [mellin, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx₀ : 0 < x := hx
    by_cases hx₁ : x ∈ Ioc 0 1
    · simp only [logTerm, indicator_of_mem hx₁]
      rw [norm_smul, norm_smul, norm_neg, norm_inv, hc, norm_cpow_eq_rpow_re_of_pos hx₀,
        norm_cpow_eq_rpow_re_of_pos hx₀]
      push_cast [ofReal_cpow hx₀.le, sub_re, add_re, one_re, natCast_re, smul_eq_mul]
      ring
    · simp [logTerm, indicator_of_notMem hx₁]
  · rw [(hasMellin_logTerm (s := (s.re : ℂ)) (by simpa using hs) n).2]
    push_cast
    ring

/-- For `0 < x < 1` this is the logarithmic series; for `x ∉ (0, 1]` all terms vanish. -/
private theorem hasSum_logTerm {x : ℝ} (hx : x ≠ 1) :
    HasSum (fun n => logTerm n x)
      ((Ioc 0 1).indicator (fun x : ℝ => (Real.log (1 - x) : ℂ)) x) := by
  by_cases hx₁ : x ∈ Ioc 0 1
  · have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one (x := x)
      (by rw [abs_of_pos hx₁.1]; exact lt_of_le_of_ne hx₁.2 hx)).neg
    rw [neg_neg, ← hasSum_ofReal] at hlog
    rw [indicator_of_mem hx₁]
    refine hlog.congr_fun fun n => ?_
    rw [logTerm, indicator_of_mem hx₁, smul_eq_mul, ← Nat.cast_add_one, cpow_natCast]
    push_cast
    ring
  · simp [logTerm, indicator_of_notMem hx₁]

/-- **The Mellin pair of `log (1 - x)` on `(0, 1]`.** For `Re s > -1` and `s ≠ 0` the integral
converges absolutely and `∫₀¹ x ^ (s - 1) log (1 - x) dx = -(ψ(s + 1) + γ) / s`. -/
theorem hasMellin_indicator_Ioc_log_one_sub {s : ℂ} (hs : -1 < s.re) (hs₀ : s ≠ 0) :
    HasMellin ((Ioc 0 1).indicator fun x : ℝ => (Real.log (1 - x) : ℂ)) s
      (-(digamma (s + 1) + Real.eulerMascheroniConstant) / s) := by
  have hsum : Summable fun n => ∫ x : ℝ in Ioi 0, ‖(x : ℂ) ^ (s - 1) • logTerm n x‖ := by
    simp only [integral_norm_cpow_smul_logTerm hs]
    have hs' : 0 < s.re + 1 := by linarith
    have h (x : ℝ) (hx : 0 < x) : Summable fun n : ℕ => 1 / (x + n) ^ 2 :=
      (Real.hasSum_deriv_digamma fun m => by linarith [m.cast_nonneg (α := ℝ)]).summable
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((h 1 one_pos).add (h _ hs'))
    have h₁ := two_mul_le_add_sq (n + 1 : ℝ)⁻¹ (s.re + 1 + n)⁻¹
    have h₂ : 0 ≤ (n + 1 : ℝ)⁻¹ * (s.re + 1 + n)⁻¹ := by positivity
    rw [one_div, one_div, ← inv_pow, ← inv_pow, add_comm (1 : ℝ)]
    linarith
  have hae : (fun x => ∑' n, logTerm n x) =ᵐ[volume.restrict (Ioi 0)]
      (Ioc 0 1).indicator fun x : ℝ => (Real.log (1 - x) : ℂ) := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with x hx
    exact (hasSum_logTerm hx).tsum_eq
  convert (hasMellin_congr_ae hae).1 (hasMellin_tsum (fun n => (hasMellin_logTerm hs n).1) hsum)
    using 1
  have hne (m : ℕ) : s + 1 ≠ -(m : ℂ) := fun h => by
    have hre : s.re + 1 = -(m : ℝ) := by simpa using congrArg re h
    linarith [m.cast_nonneg (α := ℝ)]
  refine ((((hasSum_gaussSeries hne).neg.div_const s).congr_fun fun n => ?_).tsum_eq).symm
  rw [(hasMellin_logTerm hs n).2]
  have h₁ : (n : ℂ) + 1 ≠ 0 := n.cast_add_one_ne_zero
  have h₂ : s + 1 + n ≠ 0 := fun h => hne n (by linear_combination h)
  field_simp
  ring

/-- **The Mellin pair of `log |1 - x|`.** For `-1 < Re s < 0` the integral converges absolutely and
`∫₀^∞ x ^ (s - 1) log |1 - x| dx = π cot(π s) / s`. -/
theorem hasMellin_log_abs_one_sub {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 0) :
    HasMellin (fun x : ℝ => (Real.log |1 - x| : ℂ)) s
      (π * cos (π * s) / (s * sin (π * s))) := by
  have hs : s ≠ 0 := by rintro rfl; simp at hs₁
  have hn : 0 < (-s).re := by simpa using hs₁
  have hint (n : ℤ) : s ≠ n := by
    rintro rfl
    norm_cast at hs₀ hs₁
    omega
  -- For `x > 1`, `log |1 - x| = log (1 - x⁻¹) - log x⁻¹`.
  have h₁ := hasMellin_indicator_Ioc_log_one_sub hs₀ hs
  have h₂ := hasMellin_indicator_Ioc_log_one_sub (s := -s) (by linarith) (neg_ne_zero.2 hs)
  have h₃ := hasMellin_indicator_Ioc_log_pow hn 1
  simp only [pow_one] at h₃
  have h₄ := hasMellin_sub h₂.1 h₃.1
  have h₅ := (mellin_comp_inv _ s).trans h₄.2
  have h := hasMellin_add h₁.1 ((mellinConvergent_comp_inv_iff _ s).2 h₄.1)
  rw [h₅, h₁.2, h₂.2, h₃.2] at h
  convert (hasMellin_congr fun x hx => ?_).1 h using 1
  · rw [neg_add_eq_sub, digamma_one_sub hint, cot_eq_cos_div_sin,
      digamma_apply_add_one s fun m => by simpa using hint (-m)]
    field_simp
    ring
  · have hx₀ : 0 < x := hx
    rcases lt_trichotomy x 1 with hx₁ | rfl | hx₁
    · have hi : x⁻¹ ∉ Ioc 0 1 := fun h => ((one_lt_inv₀ hx₀).2 hx₁).not_ge h.2
      simp only [indicator_of_mem (show x ∈ Ioc 0 1 from ⟨hx₀, hx₁.le⟩), indicator_of_notMem hi,
        sub_zero, add_zero, abs_of_pos (sub_pos.2 hx₁)]
    · simp
    · have hi : x⁻¹ ∈ Ioc 0 1 := ⟨inv_pos.2 hx₀, inv_le_one_of_one_le₀ hx₁.le⟩
      have hne : 1 - x⁻¹ ≠ 0 := (sub_pos.2 (inv_lt_one_of_one_lt₀ hx₁)).ne'
      have hlog : Real.log |1 - x| = Real.log (1 - x⁻¹) - Real.log x⁻¹ := by
        rw [← Real.log_div hne (inv_pos.2 hx₀).ne', abs_sub_comm, abs_of_pos (sub_pos.2 hx₁),
          sub_div, div_self (inv_pos.2 hx₀).ne', one_div, inv_inv]
      rw [indicator_of_notMem fun h : x ∈ Ioc 0 1 => hx₁.not_ge h.2, indicator_of_mem hi,
        indicator_of_mem hi, zero_add, hlog, ofReal_sub]

end TauCeti
