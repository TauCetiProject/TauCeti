/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Gamma.Integral.ComplexRate

/-!
# Fourier inversion of inverse powers `(a + 2πiω)⁻ˢ`

For `s, a : ℂ` with `0 < s.re` and `0 < a.re`, the one-sided Gamma kernel
`t ↦ (t : ℂ) ^ (s - 1) * exp (-(a * t))` on `(0, ∞)` has Fourier transform
`ω ↦ Γ(s) * (a + 2πiω) ^ (-s)`. When `1 < s.re`, both the kernel and its Fourier transform are
integrable and the kernel is continuous on `ℝ`, so Fourier inversion recovers Laplace's integral
for `1 / Γ(s)`:
```text
∫ ω : ℝ, 𝐞 (ω * α) • (a + 2πiω) ^ (-s) = 1_{(0, ∞)}(α) * α ^ (s - 1) * exp (-(a * α)) / Γ(s).
```
Specializing to `s = n : ℕ` (`2 ≤ n`) gives the inverse-power Fourier integral with denominator
`(n - 1)!` (and for `α ≤ 0`, the Bochner integral vanishes for every `n : ℕ`).

## Main results

* `TauCeti.fourier_indicator_Ioi_cpow_mul_exp_neg_mul`: the Fourier transform of the one-sided
  Gamma kernel `1_{(0, ∞)}(t) * t ^ (s - 1) * exp (-(a * t))` is `Γ(s) * (a + 2πiω) ^ (-s)`.
* `TauCeti.integrable_add_two_pi_I_mul_cpow_neg`: integrability of `ω ↦ (a + 2πiω) ^ (-s)` on `ℝ`
  for `1 < s.re` and `a.re ≠ 0`.
* `TauCeti.integrable_sub_I_mul_cpow_neg`: the same for `t ↦ (z - it) ^ (-s)`, by rescaling.
* `TauCeti.fourierInv_add_two_pi_I_mul_cpow_neg`: Fourier inversion of `ω ↦ (a + 2πiω) ^ (-s)` on
  `ℝ` for `1 < s.re` and `0 < a.re`.
* `TauCeti.integral_fourierChar_smul_add_two_pi_I_mul_pow_inv`,
  `TauCeti.integral_fourierChar_smul_add_two_pi_I_mul_pow_inv_eq_zero_of_nonpos`: explicit
  natural-power forms (`α > 0` for `2 ≤ n`, and `α ≤ 0` for all `n : ℕ`).

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113
  (1965), 1–87.

## Provenance

The specialization to natural powers is adapted from `grh-lean`
(`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026 Anthropic PBC),
`grh/src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` (`New.integral_fourierChar_mul_inv_pow`),
generalized here to complex exponents `1 < s.re` and arbitrary right half-plane parameters
`0 < a.re` (and `a.re ≠ 0` for integrability).
-/

public section

open Complex MeasureTheory Real Set
open scoped FourierTransform

namespace TauCeti

/-! ### Fourier transform and inversion of `(a + 2πiω)⁻ˢ` -/

private theorem add_two_pi_I_mul_ne_zero {a : ℂ} (ha : a.re ≠ 0) (ω : ℝ) :
    a + 2 * Real.pi * Complex.I * ω ≠ 0 :=
  fun h0 ↦ ha (by simpa using congrArg Complex.re h0)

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
        RCLike.inner_apply', conj_trivial, smul_eq_mul]
      rw [← mul_left_comm ((t : ℂ) ^ (s - 1)) (cexp _), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp [indicator_of_notMem ht]
  rw [hrewrite, integral_indicator measurableSet_Ioi]
  exact Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hs hre

private theorem norm_add_two_pi_I_mul_eq {a : ℂ} (ha : a.re ≠ 0) (ω : ℝ) :
    ‖a + 2 * Real.pi * Complex.I * ω‖ =
      |a.re| * (1 + ‖(2 * Real.pi / |a.re|) * ω + a.im / |a.re|‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  have ha_pos : 0 < |a.re| := abs_pos.mpr ha
  have hre : (a + 2 * Real.pi * Complex.I * ω).re = a.re := by simp
  have him : (a + 2 * Real.pi * Complex.I * ω).im = a.im + 2 * Real.pi * ω := by simp
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hpow : ((1 + ‖(2 * Real.pi / |a.re|) * ω + a.im / |a.re|‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 =
      1 + ((2 * Real.pi / |a.re|) * ω + a.im / |a.re|) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [Real.norm_eq_abs]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him, mul_pow, hpow, ← sq, ← sq_abs a.re]
  field_simp [ha_pos.ne']
  ring

private theorem norm_add_two_pi_I_mul_cpow_neg_le {s a : ℂ} (ha : a.re ≠ 0) (ω : ℝ) :
    ‖(a + 2 * Real.pi * Complex.I * ω) ^ (-s)‖ ≤
      |a.re| ^ (-s.re) * Real.exp (|s.im| * Real.pi) *
        (1 + ‖(2 * Real.pi / |a.re|) * ω + a.im / |a.re|‖ ^ 2) ^ (-s.re / 2) := by
  have ha_pos : 0 < |a.re| := abs_pos.mpr ha
  let z : ℂ := a + 2 * Real.pi * Complex.I * ω
  have hnorm_cpow : ‖z ^ (-s)‖ = ‖z‖ ^ (-s.re) * Real.exp (z.arg * s.im) := by
    rw [Complex.norm_cpow_of_ne_zero (add_two_pi_I_mul_ne_zero ha ω), div_eq_mul_inv,
      ← Real.exp_neg, Complex.neg_re, Complex.neg_im, mul_neg, neg_neg]
  have harg : z.arg * s.im ≤ |s.im| * Real.pi := by
    calc z.arg * s.im ≤ |z.arg * s.im| := le_abs_self _
      _ = |z.arg| * |s.im| := abs_mul _ _
      _ ≤ Real.pi * |s.im| := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi z) (abs_nonneg _)
      _ = |s.im| * Real.pi := mul_comm _ _
  have hnorm_rpow : ‖z‖ ^ (-s.re) =
      |a.re| ^ (-s.re) * (1 + ‖(2 * Real.pi / |a.re|) * ω + a.im / |a.re|‖ ^ 2) ^ (-s.re / 2) := by
    rw [norm_add_two_pi_I_mul_eq ha ω, Real.mul_rpow ha_pos.le (by positivity),
      ← Real.rpow_mul (by positivity), one_div, inv_mul_eq_div]
  calc ‖z ^ (-s)‖
      = ‖z‖ ^ (-s.re) * Real.exp (z.arg * s.im) := hnorm_cpow
    _ ≤ ‖z‖ ^ (-s.re) * Real.exp (|s.im| * Real.pi) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (Real.rpow_nonneg (norm_nonneg _) _)
    _ = |a.re| ^ (-s.re) * Real.exp (|s.im| * Real.pi) *
          (1 + ‖(2 * Real.pi / |a.re|) * ω + a.im / |a.re|‖ ^ 2) ^ (-s.re / 2) := by
        rw [hnorm_rpow]; ring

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

/-- For `Re s > 1` and `Re z ≠ 0`, `t ↦ (z − it)^{−s}` is integrable on `ℝ`. -/
theorem integrable_sub_I_mul_cpow_neg {s z : ℂ} (hs : 1 < s.re) (hz : z.re ≠ 0) :
    Integrable fun t : ℝ => (z - I * t) ^ (-s) := by
  have h := (integrable_add_two_pi_I_mul_cpow_neg hs hz).comp_mul_left'
    (R := -(2 * π)⁻¹) (by simp [Real.pi_ne_zero])
  refine h.congr (.of_forall fun t => ?_)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  dsimp only
  congr 1
  push_cast
  field_simp
  ring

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
  have hf_cont : Continuous f := Complex.continuous_indicator_Ioi_cpow_mul_exp_neg_mul hs
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hf_fourier_int) α
  rw [hf_fourier, Real.fourierInv_eq] at hinv
  rw [Real.fourierInv_eq]
  simp_rw [← mul_smul_comm] at hinv
  rw [integral_const_mul] at hinv
  have hres : ∫ ω : ℝ, Real.fourierChar (inner ℝ ω α) •
        (a + 2 * Real.pi * Complex.I * ω) ^ (-s) = f α / Complex.Gamma s :=
    eq_div_of_mul_eq hγ (by rw [mul_comm]; exact hinv)
  rw [hres]
  by_cases hα : α ∈ Ioi (0 : ℝ)
  · simp [f, indicator_of_mem hα]
  · simp [f, indicator_of_notMem hα]

private theorem integral_fourierChar_smul_add_two_pi_I_mul_pow_inv_eq_indicator {a : ℂ}
    (ha : 0 < a.re) {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    ∫ ω : ℝ, Real.fourierChar (ω * α) • ((a + 2 * Real.pi * Complex.I * ω) ^ n)⁻¹ =
      (Ioi (0 : ℝ)).indicator
        (fun t : ℝ ↦ (t : ℂ) ^ (n - 1) * cexp (-(a * t)) / ((n - 1).factorial : ℂ)) α := by
  have hs : 1 < ((n : ℂ)).re := by
    simpa using (show (1 : ℝ) < n by exact_mod_cast (by omega : 1 < n))
  have h := fourierInv_add_two_pi_I_mul_cpow_neg hs ha α
  rw [Real.fourierInv_eq] at h
  have hpow : (fun ω : ℝ ↦ Real.fourierChar (inner ℝ ω α) •
      (a + 2 * Real.pi * Complex.I * ω) ^ (-(n : ℂ))) =
      fun ω : ℝ ↦ Real.fourierChar (ω * α) • ((a + 2 * Real.pi * Complex.I * ω) ^ n)⁻¹ := by
    ext ω
    rw [RCLike.inner_apply', conj_trivial, Complex.cpow_neg, Complex.cpow_natCast]
  rw [hpow] at h
  rw [h]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_cases hα : α ∈ Ioi (0 : ℝ)
  · simp [indicator_of_mem hα, Complex.Gamma_nat_eq_factorial, Complex.cpow_natCast]
  · simp [indicator_of_notMem hα]

/-- Explicit inverse-power Fourier integral for natural `n ≥ 2`, `0 < a.re`, and `0 < α`:
`∫ ω : ℝ, 𝐞 (ω * α) • ((a + 2πiω) ^ n)⁻¹ = α ^ (n - 1) * exp (-(a * α)) / (n - 1)!`. -/
theorem integral_fourierChar_smul_add_two_pi_I_mul_pow_inv {a : ℂ} (ha : 0 < a.re) {n : ℕ}
    (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) :
    ∫ ω : ℝ, Real.fourierChar (ω * α) • ((a + 2 * Real.pi * Complex.I * ω) ^ n)⁻¹ =
      (α : ℂ) ^ (n - 1) * cexp (-(a * α)) / ((n - 1).factorial : ℂ) := by
  rw [integral_fourierChar_smul_add_two_pi_I_mul_pow_inv_eq_indicator ha hn α, indicator_of_mem hα]

private theorem norm_add_two_pi_I_mul_le_of_one_le {a : ℂ} {ω : ℝ} (hω : 1 ≤ ω) :
    ‖a + 2 * Real.pi * Complex.I * ω‖ ≤ (‖a‖ + 2 * Real.pi) * ω := by
  have hω0 : 0 < ω := lt_of_lt_of_le zero_lt_one hω
  calc ‖a + 2 * Real.pi * Complex.I * ω‖
      ≤ ‖a‖ + ‖2 * Real.pi * Complex.I * ω‖ := norm_add_le _ _
    _ = ‖a‖ + 2 * Real.pi * ω := by simp [abs_of_pos hω0]
    _ ≤ ‖a‖ * ω + 2 * Real.pi * ω := by gcongr; exact le_mul_of_one_le_right (norm_nonneg a) hω
    _ = (‖a‖ + 2 * Real.pi) * ω := by ring

private theorem not_integrable_fourierChar_smul_inv_add_two_pi_I_mul {a : ℂ} (ha : a.re ≠ 0)
    (α : ℝ) :
    ¬ Integrable (fun ω : ℝ ↦ Real.fourierChar (ω * α) • (a + 2 * Real.pi * Complex.I * ω)⁻¹)
      volume := by
  intro hint
  have hnorm : IntegrableOn (fun ω : ℝ ↦ ‖(a + 2 * Real.pi * Complex.I * ω)⁻¹‖) (Ioi 1) volume := by
    simpa [Circle.smul_def, smul_eq_mul] using hint.norm.integrableOn (s := Ioi (1 : ℝ))
  have hmeas : AEStronglyMeasurable (fun ω : ℝ ↦ ω ^ (-1 : ℝ)) (volume.restrict (Ioi 1)) :=
    (continuousOn_id.rpow_const fun ω hω ↦
      Or.inl (lt_trans zero_lt_one (mem_Ioi.mp hω)).ne').aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ᵐ ω : ℝ ∂volume.restrict (Ioi (1 : ℝ)),
      ‖ω ^ (-1 : ℝ)‖ ≤ (‖a‖ + 2 * Real.pi) * ‖(a + 2 * Real.pi * Complex.I * ω)⁻¹‖ := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun ω hω ↦ ?_)
    have hω1 : 1 ≤ ω := le_of_lt (mem_Ioi.mp hω)
    have hω0 : 0 < ω := lt_of_lt_of_le zero_lt_one hω1
    have hpos : 0 < ‖a + 2 * Real.pi * Complex.I * ω‖ :=
      norm_pos_iff.mpr (add_two_pi_I_mul_ne_zero ha ω)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hω0.le _), Real.rpow_neg_one, norm_inv]
    have hle := norm_add_two_pi_I_mul_le_of_one_le (a := a) hω1
    field_simp
    linarith
  have hinv_int : IntegrableOn (fun ω : ℝ ↦ ω ^ (-1 : ℝ)) (Ioi 1) volume :=
    (hnorm.const_mul (‖a‖ + 2 * Real.pi)).mono' hmeas hbound
  exact (integrableOn_Ioi_rpow_iff zero_lt_one).mp hinv_int |>.not_ge le_rfl

/-- For `0 < a.re`, any `n : ℕ`, and `α ≤ 0`, the Bochner integral of
`ω ↦ 𝐞 (ω * α) • ((a + 2πiω) ^ n)⁻¹` over `ℝ` equals `0`: for `2 ≤ n` this comes from Fourier
inversion (the one-sided Gamma kernel vanishes on `(-∞, 0]`), while for `n ≤ 1` the integrand is
not integrable on `ℝ` and `0` is the default Bochner value of an undefined integral. -/
theorem integral_fourierChar_smul_add_two_pi_I_mul_pow_inv_eq_zero_of_nonpos {a : ℂ} (ha : 0 < a.re)
    (n : ℕ) {α : ℝ} (hα : α ≤ 0) :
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
    rw [integral_fourierChar_smul_add_two_pi_I_mul_pow_inv_eq_indicator ha (by omega) α,
      indicator_of_notMem (not_lt.mpr hα)]

end TauCeti
