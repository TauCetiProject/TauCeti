/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Fourier inversion of inverse powers `(a + 2πiω)⁻ˢ` and archimedean norm-density integral

For `s, a : ℂ` with `0 < s.re` and `0 < a.re`, the one-sided Gamma kernel
`t ↦ (t : ℂ) ^ (s - 1) * exp (-(a * t))` on `(0, ∞)` has Fourier transform
`ω ↦ Γ(s) * (a + 2πiω) ^ (-s)`. When `1 < s.re`, both the kernel and its Fourier transform are
integrable and the kernel is continuous on `ℝ`, so Fourier inversion recovers Laplace's integral
for `1 / Γ(s)`:
```text
∫ ω : ℝ, 𝐞 (ω * α) • (a + 2πiω) ^ (-s) = 1_{(0, ∞)}(α) * α ^ (s - 1) * exp (-(a * α)) / Γ(s).
```
Specializing to `s = n : ℕ` (`2 ≤ n`) gives the inverse-power Fourier integral with denominator
`(n - 1)!` (and for `α ≤ 0`, the Bochner integral vanishes for every `n : ℕ`). Combining this with
`TauCeti.integral_gaussian_mul_fourierChar_complex` evaluates the archimedean Gaussian-character
norm-density integral over `ℂ^ι`.

## Main results

* `TauCeti.fourier_indicator_Ioi_cpow_mul_exp_neg_mul`: the Fourier transform of the one-sided
  Gamma kernel `1_{(0, ∞)}(t) * t ^ (s - 1) * exp (-(a * t))` is `Γ(s) * (a + 2πiω) ^ (-s)`.
* `TauCeti.integrable_add_two_pi_I_mul_cpow_neg`: integrability of `ω ↦ (a + 2πiω) ^ (-s)` on `ℝ`
  for `1 < s.re` and `a.re ≠ 0`.
* `TauCeti.fourierInv_add_two_pi_I_mul_cpow_neg`: Fourier inversion of `ω ↦ (a + 2πiω) ^ (-s)` on
  `ℝ` for `1 < s.re` and `0 < a.re`.
* `TauCeti.integral_fourierChar_smul_inv_pow`,
  `TauCeti.integral_fourierChar_smul_inv_pow_of_nonpos`: explicit natural-power forms (`α > 0`
  for `2 ≤ n`, and `α ≤ 0` for all `n : ℕ`).
* `TauCeti.integral_fourierChar_smul_integral_gaussian_complex`: the archimedean norm-density
  integral combining `TauCeti.integral_gaussian_mul_fourierChar_complex` and inverse-power Fourier
  inversion.

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113
  (1965), 1–87.

## Provenance

The specialization to natural powers and the archimedean norm-density integral are adapted from
`grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026 Anthropic PBC),
`grh/src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` (`New.integral_fourierChar_mul_inv_pow`),
generalized here to complex exponents `1 < s.re`, arbitrary right half-plane parameters `0 < a.re`
(and `a.re ≠ 0` for integrability), and arbitrary finite index types `ι`.
-/

public section

open Complex MeasureTheory Real Set
open scoped FourierTransform

namespace TauCeti

/-! ### Fourier transform and inversion of `(a + 2πiω)⁻ˢ` -/

/-- The Fourier transform of the one-sided Gamma kernel `1_{(0, ∞)}(t) * t ^ (s - 1) * exp (-a t)`
at `ω : ℝ` is `Γ(s) * (a + 2πiω) ^ (-s)` for `0 < s.re` and `0 < a.re`. -/
theorem fourier_indicator_Ioi_cpow_mul_exp_neg_mul {s a : ℂ} (hs : 0 < s.re) (ha : 0 < a.re)
    (ω : ℝ) :
    FourierTransform.fourier
        ((Ioi (0 : ℝ)).indicator fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * cexp (-(a * t))) ω =
      Complex.Gamma s * (a + 2 * Real.pi * Complex.I * ω) ^ (-s) := by
  rw [Real.fourier_eq]
  have hre : 0 < (a + 2 * Real.pi * Complex.I * ω).re := by
    simpa [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im] using ha
  have hrewrite :
      (fun t : ℝ ↦ Real.fourierChar (-inner ℝ t ω) •
          (Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * cexp (-(a * u))) t) =
        (Ioi (0 : ℝ)).indicator
          (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * cexp (-((a + 2 * Real.pi * Complex.I * ω) * t))) := by
    ext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem ht, Circle.smul_def, Real.fourierChar_apply,
        RCLike.inner_apply, conj_trivial, smul_eq_mul]
      rw [← mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp [indicator_of_notMem ht]
  rw [hrewrite, integral_indicator measurableSet_Ioi]
  exact Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hs hre

private theorem norm_add_two_pi_I_mul_cpow_neg_le {s a : ℂ} (ha : a.re ≠ 0) (ω : ℝ) :
    ‖(a + 2 * Real.pi * Complex.I * ω) ^ (-s)‖ ≤
      |a.re| ^ (-s.re) * Real.exp (|s.im| * Real.pi) *
        (1 + ‖(2 * Real.pi / |a.re|) * ω + a.im / |a.re|‖ ^ 2) ^ (-s.re / 2) := by
  have ha_pos : 0 < |a.re| := abs_pos.mpr ha
  have hne : a + 2 * Real.pi * Complex.I * ω ≠ 0 := fun h0 ↦
    ha (by simpa using congrArg Complex.re h0)
  rw [Complex.norm_cpow_of_ne_zero hne]
  simp only [Complex.neg_re, Complex.neg_im]
  have hnorm_eq : ‖a + 2 * Real.pi * Complex.I * ω‖ =
      |a.re| * (1 + ‖(2 * Real.pi / |a.re|) * ω + a.im / |a.re|‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    have hsq : ‖a + 2 * Real.pi * Complex.I * ω‖ ^ 2 =
        |a.re| ^ 2 * (1 + ‖(2 * Real.pi / |a.re|) * ω + a.im / |a.re|‖ ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
      simp
      field_simp [ha_pos.ne']
      rw [sq_abs]
      ring
    have hsqrt := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg |a.re|),
      Real.sqrt_sq ha_pos.le, Real.sqrt_eq_rpow] at hsqrt
    exact hsqrt
  rw [hnorm_eq, Real.mul_rpow ha_pos.le (by positivity), ← Real.rpow_mul (by positivity),
    div_eq_mul_inv, ← Real.exp_neg]
  have hneg : -((a + 2 * Real.pi * Complex.I * ω).arg * -s.im) =
      s.im * (a + 2 * Real.pi * Complex.I * ω).arg := by ring
  rw [hneg]
  have hexp_le : Real.exp (s.im * (a + 2 * Real.pi * Complex.I * ω).arg) ≤
      Real.exp (|s.im| * Real.pi) := by
    refine Real.exp_le_exp.mpr ?_
    calc s.im * (a + 2 * Real.pi * Complex.I * ω).arg
        ≤ |s.im * (a + 2 * Real.pi * Complex.I * ω).arg| := le_abs_self _
      _ = |s.im| * |(a + 2 * Real.pi * Complex.I * ω).arg| := abs_mul _ _
      _ ≤ |s.im| * Real.pi := by gcongr; exact Complex.abs_arg_le_pi _
  calc |a.re| ^ (-s.re) *
        (1 + ‖(2 * Real.pi / |a.re|) * ω + a.im / |a.re|‖ ^ 2) ^ (1 / 2 * -s.re) *
        Real.exp (s.im * (a + 2 * Real.pi * Complex.I * ω).arg)
      ≤ |a.re| ^ (-s.re) *
          (1 + ‖(2 * Real.pi / |a.re|) * ω + a.im / |a.re|‖ ^ 2) ^ (1 / 2 * -s.re) *
          Real.exp (|s.im| * Real.pi) := by gcongr
    _ = |a.re| ^ (-s.re) * Real.exp (|s.im| * Real.pi) *
          (1 + ‖(2 * Real.pi / |a.re|) * ω + a.im / |a.re|‖ ^ 2) ^ (-s.re / 2) := by
        ring_nf

/-- For `1 < s.re` and `a.re ≠ 0`, the function `ω ↦ (a + 2πiω) ^ (-s)` is integrable on `ℝ`. -/
theorem integrable_add_two_pi_I_mul_cpow_neg {s a : ℂ} (hs : 1 < s.re) (ha : a.re ≠ 0) :
    Integrable (fun ω : ℝ ↦ (a + 2 * Real.pi * Complex.I * ω) ^ (-s)) volume := by
  have hmeas : AEStronglyMeasurable (fun ω : ℝ ↦ (a + 2 * Real.pi * Complex.I * ω) ^ (-s)) volume :=
    ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).measurable.pow_const
      (-s)).aestronglyMeasurable
  have hdom_base : Integrable (fun u : ℝ ↦ (1 + ‖u‖ ^ 2) ^ (-s.re / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by simpa using hs)
  have hscale : (2 * Real.pi / |a.re| : ℝ) ≠ 0 :=
    div_ne_zero (by positivity) (abs_ne_zero.mpr ha)
  have hdom : Integrable (fun ω : ℝ ↦
      (|a.re| ^ (-s.re) * Real.exp (|s.im| * Real.pi)) *
        (1 + ‖(2 * Real.pi / |a.re|) * ω + a.im / |a.re|‖ ^ 2) ^ (-s.re / 2)) volume :=
    (hdom_base.comp_add_right (a.im / |a.re|)).comp_mul_left' hscale |>.const_mul _
  exact hdom.mono' hmeas (Filter.Eventually.of_forall (norm_add_two_pi_I_mul_cpow_neg_le ha))

private theorem continuous_indicator_Ioi_cpow_mul_exp_neg_mul {s a : ℂ} (hs : 1 < s.re) :
    Continuous
      ((Ioi (0 : ℝ)).indicator fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * cexp (-(a * t))) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact continuousAt_const.congr
      ((isOpen_Iio.eventually_mem ht).mono fun u hu ↦
        (indicator_of_notMem (not_lt.mpr (le_of_lt hu)) _).symm)
  · rw [ContinuousAt, indicator_of_notMem (lt_irrefl 0), Metric.tendsto_nhds]
    intro ε hε
    have hsub : 0 < (s - 1).re := by simp; linarith
    have hsub_ne : s - 1 ≠ 0 := fun h ↦ by rw [h] at hsub; simp at hsub
    have hlim : Filter.Tendsto (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * cexp (-(a * u)))
        (nhds 0) (nhds 0) := by
      have h1 : Filter.Tendsto (fun u : ℝ ↦ (u : ℂ) ^ (s - 1)) (nhds 0) (nhds 0) :=
        (Complex.continuous_ofReal_cpow_const hsub).continuousAt.tendsto.trans (by
          simp [Complex.zero_cpow hsub_ne])
      simpa using h1.mul ((continuous_const.mul Complex.continuous_ofReal).neg.cexp.continuousAt)
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with u hu
    by_cases hu0 : u ∈ Ioi (0 : ℝ)
    · simpa only [indicator_of_mem hu0] using hu
    · simpa only [indicator_of_notMem hu0, dist_self] using hε
  · have hcont_at : ContinuousAt (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * cexp (-(a * u))) t := by
      refine ContinuousAt.mul ?_ (by fun_prop)
      exact ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by simpa using ht))
    exact hcont_at.congr
      ((isOpen_Ioi.eventually_mem ht).mono fun u hu ↦
        (indicator_of_mem hu (fun v : ℝ ↦ (v : ℂ) ^ (s - 1) * cexp (-(a * v)))).symm)

/-- **Laplace's `1 / Γ` Fourier inversion integral**: for `1 < s.re` and `0 < a.re`, the inverse
Fourier transform of `ω ↦ (a + 2πiω) ^ (-s)` recovers the one-sided Gamma density
`1_{(0, ∞)}(α) * α ^ (s - 1) * exp (-(a * α)) / Γ(s)` at every `α : ℝ`. -/
theorem fourierInv_add_two_pi_I_mul_cpow_neg {s a : ℂ} (hs : 1 < s.re) (ha : 0 < a.re) (α : ℝ) :
    FourierTransformInv.fourierInv (fun ω : ℝ ↦ (a + 2 * Real.pi * Complex.I * ω) ^ (-s)) α =
      (Ioi (0 : ℝ)).indicator
        (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * cexp (-(a * t)) / Complex.Gamma s) α := by
  let f : ℝ → ℂ := (Ioi (0 : ℝ)).indicator fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * cexp (-(a * t))
  have hs0 : 0 < s.re := by linarith
  have hγ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have hf_int : Integrable f volume :=
    (Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi hs0 ha).integrable_indicator measurableSet_Ioi
  have hf_fourier : FourierTransform.fourier f =
      fun ω : ℝ ↦ Complex.Gamma s * (a + 2 * Real.pi * Complex.I * ω) ^ (-s) :=
    funext (fourier_indicator_Ioi_cpow_mul_exp_neg_mul hs0 ha)
  have hf_fourier_int : Integrable (FourierTransform.fourier f) volume := by
    rw [hf_fourier]
    exact (integrable_add_two_pi_I_mul_cpow_neg hs ha.ne').const_mul _
  have hf_cont : Continuous f := continuous_indicator_Ioi_cpow_mul_exp_neg_mul hs
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hf_fourier_int) α
  rw [hf_fourier, Real.fourierInv_eq] at hinv
  rw [Real.fourierInv_eq]
  have hpull : ∫ ω : ℝ, Real.fourierChar (inner ℝ ω α) •
        (Complex.Gamma s * (a + 2 * Real.pi * Complex.I * ω) ^ (-s)) =
      Complex.Gamma s * ∫ ω : ℝ, Real.fourierChar (inner ℝ ω α) •
        (a + 2 * Real.pi * Complex.I * ω) ^ (-s) := by
    rw [← integral_const_mul]
    congr 1; ext ω
    simp [Circle.smul_def, smul_eq_mul, mul_left_comm]
  rw [hpull] at hinv
  have hres : ∫ ω : ℝ, Real.fourierChar (inner ℝ ω α) •
        (a + 2 * Real.pi * Complex.I * ω) ^ (-s) = f α / Complex.Gamma s :=
    eq_div_of_mul_eq hγ (by rw [mul_comm]; exact hinv)
  rw [hres]
  by_cases hα : α ∈ Ioi (0 : ℝ)
  · simp [f, indicator_of_mem hα]
  · simp [f, indicator_of_notMem hα]

/-- Explicit inverse-power Fourier integral for natural `n ≥ 2`, `0 < a.re`, and `0 < α`:
`∫ ω : ℝ, 𝐞 (ω * α) • ((a + 2πiω) ^ n)⁻¹ = α ^ (n - 1) * exp (-(a * α)) / (n - 1)!`. -/
theorem integral_fourierChar_smul_inv_pow {a : ℂ} (ha : 0 < a.re) {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : 0 < α) :
    ∫ ω : ℝ, Real.fourierChar (ω * α) • ((a + 2 * Real.pi * Complex.I * ω) ^ n)⁻¹ =
      (α : ℂ) ^ (n - 1) * cexp (-(a * α)) / ((n - 1).factorial : ℂ) := by
  have hs : 1 < ((n : ℂ)).re := by
    simpa using (show (1 : ℝ) < n by exact_mod_cast (by omega : 1 < n))
  have h := fourierInv_add_two_pi_I_mul_cpow_neg hs ha α
  rw [Real.fourierInv_eq, indicator_of_mem hα] at h
  have hpow : (fun ω : ℝ ↦ Real.fourierChar (inner ℝ ω α) •
      (a + 2 * Real.pi * Complex.I * ω) ^ (-(n : ℂ))) =
      fun ω : ℝ ↦ Real.fourierChar (ω * α) • ((a + 2 * Real.pi * Complex.I * ω) ^ n)⁻¹ := by
    ext ω
    rw [RCLike.inner_apply, conj_trivial, mul_comm, Complex.cpow_neg, Complex.cpow_natCast]
  rw [hpow] at h
  rw [h]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [Complex.Gamma_nat_eq_factorial, Complex.cpow_natCast]

private theorem not_integrable_fourierChar_smul_inv_add_two_pi_I_mul {a : ℂ} (ha : a.re ≠ 0)
    (α : ℝ) :
    ¬ Integrable (fun ω : ℝ ↦ Real.fourierChar (ω * α) • (a + 2 * Real.pi * Complex.I * ω)⁻¹)
      volume := by
  intro hint
  have hnorm : IntegrableOn (fun ω : ℝ ↦ ‖(a + 2 * Real.pi * Complex.I * ω)⁻¹‖) (Ioi 1) volume := by
    have h := hint.norm.integrableOn (s := Ioi (1 : ℝ))
    simpa [Circle.smul_def, smul_eq_mul] using h
  have hinv_int : IntegrableOn (fun ω : ℝ ↦ ω ^ (-1 : ℝ)) (Ioi 1) volume := by
    refine ((hnorm.const_mul (‖a‖ + 2 * Real.pi)).mono'
      ((continuousOn_id.rpow_const fun ω hω ↦
        Or.inl (ne_of_gt (lt_trans zero_lt_one (mem_Ioi.mp hω)))).aestronglyMeasurable
        measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun ω hω ↦ ?_)))
    have hω0 : 0 < ω := lt_trans zero_lt_one (mem_Ioi.mp hω)
    have hne : a + 2 * Real.pi * Complex.I * ω ≠ 0 := fun h0 ↦
      ha (by simpa using congrArg Complex.re h0)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hω0.le _), Real.rpow_neg_one, norm_inv]
    have hle : ‖a + 2 * Real.pi * Complex.I * ω‖ ≤ (‖a‖ + 2 * Real.pi) * ω := by
      calc ‖a + 2 * Real.pi * Complex.I * ω‖
          ≤ ‖a‖ + ‖2 * Real.pi * Complex.I * ω‖ := norm_add_le _ _
        _ = ‖a‖ + 2 * Real.pi * ω := by
            simp [abs_of_pos hω0]
        _ ≤ ‖a‖ * ω + 2 * Real.pi * ω := by
            gcongr; exact le_mul_of_one_le_right (norm_nonneg a) (le_of_lt (mem_Ioi.mp hω))
        _ = (‖a‖ + 2 * Real.pi) * ω := by ring
    rw [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr hne), inv_mul_eq_div, div_le_iff₀ hω0]
    exact hle
  exact (integrableOn_Ioi_rpow_iff zero_lt_one).mp hinv_int |>.not_ge le_rfl

/-- For `0 < a.re`, any `n : ℕ`, and `α ≤ 0`, the inverse-power Fourier integral vanishes. -/
theorem integral_fourierChar_smul_inv_pow_of_nonpos {a : ℂ} (ha : 0 < a.re) (n : ℕ)
    {α : ℝ} (hα : α ≤ 0) :
    ∫ ω : ℝ, Real.fourierChar (ω * α) • ((a + 2 * Real.pi * Complex.I * ω) ^ n)⁻¹ = 0 := by
  match n with
  | 0 =>
    refine integral_undef fun h ↦ ?_
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) volume := by
      simpa [Circle.smul_def, smul_eq_mul] using h.norm
    have hlt := ((integrable_const_iff.mp h1).resolve_left one_ne_zero).measure_univ_lt_top
    rw [Real.volume_univ] at hlt
    exact lt_irrefl _ hlt
  | 1 =>
    simpa only [pow_one] using
      integral_undef (not_integrable_fourierChar_smul_inv_add_two_pi_I_mul ha.ne' α)
  | n + 2 =>
    have hs : 1 < (((n + 2 : ℕ) : ℂ)).re := by
      simpa using (show (1 : ℝ) < (n + 2 : ℕ) by exact_mod_cast (by omega : 1 < n + 2))
    have h := fourierInv_add_two_pi_I_mul_cpow_neg hs ha α
    rw [Real.fourierInv_eq, indicator_of_notMem (not_lt.mpr hα)] at h
    convert h using 1
    congr 1; ext ω
    rw [RCLike.inner_apply, conj_trivial, mul_comm, Complex.cpow_neg, Complex.cpow_natCast]

/-! ### Archimedean Gaussian-character norm-density integral -/

/-- The archimedean Gaussian-character norm-density integral on `ℂ^ι` for `2 ≤ Fintype.card ι`
and `0 < α`. -/
theorem integral_fourierChar_smul_integral_gaussian_complex {ι : Type*} [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {α : ℝ} (hα : 0 < α) :
    ∫ t : ℝ, Real.fourierChar (-t * α / 2) •
        (∫ x : ι → ℂ, cexp (-(∑ j, ‖x j‖ ^ 2 : ℝ)) *
          Real.fourierChar (t * (∑ j, ‖x j‖ ^ 2) / 2)) =
      2 * (Real.pi : ℂ) ^ Fintype.card ι * (α : ℂ) ^ (Fintype.card ι - 1) * cexp (-α) /
        ((Fintype.card ι - 1).factorial : ℂ) := by
  simp_rw [integral_gaussian_mul_fourierChar_complex]
  have hconst : (fun t : ℝ ↦ Real.fourierChar (-t * α / 2) •
        ((Real.pi : ℂ) ^ Fintype.card ι * ((1 - Real.pi * Complex.I * t) ^ Fintype.card ι)⁻¹)) =
      fun t : ℝ ↦ (Real.pi : ℂ) ^ Fintype.card ι *
        (Real.fourierChar (-t * α / 2) • ((1 - Real.pi * Complex.I * t) ^ Fintype.card ι)⁻¹) := by
    ext t
    simp [Circle.smul_def, smul_eq_mul, mul_left_comm]
  rw [hconst, integral_const_mul]
  have hsub := MeasureTheory.Measure.integral_comp_mul_left
    (fun t : ℝ ↦ Real.fourierChar (-t * α / 2) •
      ((1 - Real.pi * Complex.I * t) ^ Fintype.card ι)⁻¹) (-2 : ℝ)
  have hsub' : ∫ ω : ℝ, Real.fourierChar (ω * α) •
        ((1 + 2 * Real.pi * Complex.I * ω) ^ Fintype.card ι)⁻¹ =
      (2⁻¹ : ℝ) • ∫ t : ℝ, Real.fourierChar (-t * α / 2) •
        ((1 - Real.pi * Complex.I * t) ^ Fintype.card ι)⁻¹ := by
    have heq : (fun ω : ℝ ↦ Real.fourierChar (-(-2 * ω) * α / 2) •
          ((1 - Real.pi * Complex.I * ↑(-2 * ω)) ^ Fintype.card ι)⁻¹) =
        fun ω : ℝ ↦ Real.fourierChar (ω * α) •
          ((1 + 2 * Real.pi * Complex.I * ω) ^ Fintype.card ι)⁻¹ := by
      ext ω
      congr 1
      · congr 1; ring
      · congr 2; push_cast; ring
    rw [← heq, hsub]
    norm_num
  have hint_t : ∫ t : ℝ, Real.fourierChar (-t * α / 2) •
        ((1 - Real.pi * Complex.I * t) ^ Fintype.card ι)⁻¹ =
      2 * ((α : ℂ) ^ (Fintype.card ι - 1) * cexp (-α) / ((Fintype.card ι - 1).factorial : ℂ)) := by
    have h1 := integral_fourierChar_smul_inv_pow (a := (1 : ℂ)) (by norm_num) hι hα
    rw [one_mul, hsub', Complex.real_smul] at h1
    push_cast at h1
    linear_combination 2 * h1
  rw [hint_t]
  ring

end TauCeti
