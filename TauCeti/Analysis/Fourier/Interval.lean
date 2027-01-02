/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.NonIntegrable
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Fourier transforms of interval cutoffs

For a spectrum supported on `[a, b]` with `a < b`, `TauCeti.fourierInv_div_eq_smul_fourierCoeffOn`
identifies the sample at `n / (b - a)` with the interval coefficient at `-n` times `b - a`.
For a square-integrable spectrum, `TauCeti.hasSum_norm_sq_fourierInv_div` gives Parseval on this
grid: the sample energy equals the interval width times the energy of the spectrum.

An interval integral against the Fourier kernel gives the transform of a function
extended by zero outside a closed interval. Pairing opposite frequencies gives
an interval integral against a cosine. The transform of the indicator of `[α, β]` itself is
`(β - α) exp (-π i (α + β) w) sinc (π (β - α) w)` (`TauCeti.fourier_indicator_Icc_one`).
For `α ≤ β`, its modulus is `(β - α) |sinc (π (β - α) w)|`
(`TauCeti.norm_fourier_indicator_Icc_one`), and for `α < β` its square is not integrable against
the weight `|w|` (`TauCeti.not_integrable_abs_mul_norm_fourier_indicator_Icc_sq`). Multiplied by
`2πi w`, the transform is the difference `𝐞 (-α w) - 𝐞 (-β w)` of the characters at the end points
(`TauCeti.two_pi_mul_I_mul_fourier_indicator_Icc_one`). The transform of the indicator of `(-r, r]`
has modulus at least `r` on the band `2π |t| r ≤ 1/2` (`Real.le_norm_fourier_indicator_Ioc`).
-/

public section

open Complex MeasureTheory Real Set
open scoped FourierTransform

namespace TauCeti

section Samples

open Filter
open scoped RealInnerProductSpace

/-- Sampling an inverse Fourier transform on the reciprocal grid of a frequency interval
gives the Fourier coefficients on that interval, with reversed index. -/
theorem fourierInv_div_eq_smul_fourierCoeffOn {a b : ℝ} (hab : a < b) {G : ℝ → ℂ}
    (hs : ∀ x ∉ Icc a b, G x = 0) (n : ℤ) :
    𝓕⁻ G (n / (b - a)) = (b - a) • AddCircle.fourierCoeffOn hab G (-n) := by
  let _ : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
  let F (x : ℝ) := AddCircle.fourier n (x : AddCircle (b - a)) • G x
  have hF (x : ℝ) (hx : x ∉ Icc a b) : F x = 0 := by simp [F, hs x hx]
  calc
    _ = ∫ x, F x := by
      rw [Real.fourierInv_eq']
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [F]
      have hphase : (↑(2 * π * (x * ((n : ℝ) / (b - a)))) : ℂ) * Complex.I =
          2 * π * Complex.I * n * x / ((b - a : ℝ) : ℂ) := by
        push_cast
        ring
      rw [AddCircle.fourier_coe_apply, Real.inner_apply, hphase]
    _ = ∫ x in a..b, F x := by
      rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
        setIntegral_eq_integral_of_forall_compl_eq_zero hF]
    _ = _ := by
      rw [AddCircle.fourierCoeffOn_eq_integral, neg_neg, one_div,
        smul_inv_smul₀ (sub_pos.mpr hab).ne']

/-- The sample energy at the reciprocal spacing of a frequency interval equals its width
times the energy of the spectrum. For `b ≤ a` the spectrum vanishes almost everywhere
and both energies are zero. -/
theorem hasSum_norm_sq_fourierInv_div {a b : ℝ} {G : ℝ → ℂ}
    (hG : MemLp G 2) (hs : ∀ x ∉ Icc a b, G x = 0) :
    HasSum (fun n : ℤ => ‖𝓕⁻ G (n / (b - a))‖ ^ 2) ((b - a) * ∫ x, ‖G x‖ ^ 2) := by
  by_cases hab : a < b
  case neg =>
    have hz : G =ᵐ[volume] 0 := by
      filter_upwards [Measure.ae_ne volume a] with x hx
      exact hs x fun h => hx (le_antisymm (h.2.trans (not_lt.mp hab)) h.1)
    have hi : (∫ x, ‖G x‖ ^ 2) = 0 := by
      calc
        _ = ∫ _ : ℝ, (0 : ℝ) := integral_congr_ae (hz.mono fun x h => by simp [h])
        _ = 0 := by simp
    simp_rw [Real.fourierInv_congr_ae hz]
    simp [Real.fourierInv_eq, hi]
  have h := AddCircle.hasSum_sq_fourierCoeffOn hab (hG.restrict (Ioc a b))
  have hz (x : ℝ) (hx : x ∉ Icc a b) : ‖G x‖ ^ 2 = 0 := by simp [hs x hx]
  rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz, smul_eq_mul] at h
  have hh := ((Equiv.neg ℤ).hasSum_iff.mpr h).mul_left ((b - a) ^ 2)
  have he : (b - a) ^ 2 * (b - a)⁻¹ = b - a := by
    field_simp [(sub_pos.mpr hab).ne']
  rw [← mul_assoc, he] at hh
  simpa only [fourierInv_div_eq_smul_fourierCoeffOn hab hs, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, Function.comp_apply, Equiv.neg_apply] using hh

end Samples

/-- The Fourier transform of the indicator truncation to `[a, b]` is the interval integral
of the function against the Fourier kernel. -/
theorem fourier_indicator_Icc_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) (w : ℝ) :
    𝓕 ((Icc a b).indicator f) w =
      ∫ x in a..b, Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) • f x := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← indicator_smul,
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hab]

/-- The sum of the Fourier transforms of an interval truncation at frequencies `w` and `-w`
is the interval integral against twice the cosine. -/
theorem fourier_indicator_Icc_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b : ℝ} {f : ℝ → E} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) (w : ℝ) :
    𝓕 ((Icc a b).indicator f) w + 𝓕 ((Icc a b).indicator f) (-w) =
      ∫ x in a..b, (2 * Real.cos (w * (2 * π * x))) • f x := by
  have hi (v : ℝ) : IntervalIntegrable
      (fun x ↦ Complex.exp (↑(-2 * π * x * v) * Complex.I) • f x) volume a b := by
    have hexp : Continuous (fun x : ℝ ↦ Complex.exp (↑(-2 * π * x * v) * Complex.I)) :=
      by fun_prop
    exact hf.continuousOn_smul hexp.continuousOn
  rw [fourier_indicator_Icc_eq_intervalIntegral hab, fourier_indicator_Icc_eq_intervalIntegral hab,
    ← intervalIntegral.integral_add (hi _) (hi _)]
  apply intervalIntegral.integral_congr
  intro x _
  have h₁ : ↑(-2 * π * x * w) * Complex.I = -((↑(w * (2 * π * x)) : ℂ) * I) := by
    push_cast
    ring
  have h₂ : ↑(-2 * π * x * (-w)) * Complex.I = (↑(w * (2 * π * x)) : ℂ) * I := by
    push_cast
    ring
  dsimp only
  rw [h₁, h₂, ← add_smul, ← algebraMap_smul ℂ (2 * Real.cos _) (f x)]
  congr 1
  let θ : ℝ := w * (2 * π * x)
  calc
    Complex.exp (-(↑θ * I)) + Complex.exp (↑θ * I) = 2 * Complex.cos (↑θ) := by
      rw [Complex.two_cos, neg_mul, add_comm]
    _ = ↑(2 * Real.cos θ) := by norm_cast

/-- The Fourier transform of the indicator of the interval `[α, β]` is
`(β - α) exp (-π i (α + β) w) sinc (π (β - α) w)`. -/
theorem fourier_indicator_Icc_one {α β : ℝ} (hαβ : α ≤ β) (w : ℝ) :
    𝓕 ((Icc α β).indicator (1 : ℝ → ℂ)) w =
      (β - α) * (cexp (-(π * (α + β) * w : ℝ) * I) * Real.sinc (π * (β - α) * w)) := by
  have hexp (x : ℝ) : cexp (↑(-2 * π * x * w) * I) = cexp ((-2 * π * w : ℝ) * x * I) := by
    push_cast
    ring_nf
  simp only [fourier_indicator_Icc_eq_intervalIntegral hαβ, Pi.one_apply, smul_eq_mul, mul_one,
    hexp, Real.integral_exp_mul_mul_I_eq_exp_mul_sinc]
  rw [show -2 * π * w * (α + β) / 2 = -(π * (α + β) * w) by ring,
    show -2 * π * w * (β - α) / 2 = -(π * (β - α) * w) by ring, Real.sinc_neg, ofReal_neg,
    mul_assoc]

/-- The modulus of the Fourier transform of the indicator of `[α, β]` is the interval
length times `|sinc (π (β - α) w)|`. -/
theorem norm_fourier_indicator_Icc_one {α β : ℝ} (hαβ : α ≤ β) (w : ℝ) :
    ‖𝓕 ((Icc α β).indicator (1 : ℝ → ℂ)) w‖ = (β - α) * |Real.sinc (π * (β - α) * w)| := by
  rw [fourier_indicator_Icc_one hαβ, ← Complex.ofReal_sub, ← Complex.ofReal_neg]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hαβ)]

/-- For `α < β`, the squared modulus of the Fourier transform of the indicator of `[α, β]` is not
integrable against the weight `|w|`. -/
theorem not_integrable_abs_mul_norm_fourier_indicator_Icc_sq {α β : ℝ} (hαβ : α < β) :
    ¬ Integrable fun w : ℝ ↦ |w| * ‖𝓕 ((Icc α β).indicator (1 : ℝ → ℂ)) w‖ ^ 2 := by
  intro h
  refine not_integrableOn_Ioi_mul_sq_sinc_mul (a := 0) (b := π * (β - α)) <|
    (h.const_mul ((β - α) ^ 2)⁻¹).integrableOn.congr_fun (fun w hw ↦ ?_) measurableSet_Ioi
  have hlen := (sub_pos.2 hαβ).ne'
  simp only [norm_fourier_indicator_Icc_one hαβ.le, mul_pow, sq_abs, abs_of_pos (mem_Ioi.1 hw)]
  field_simp

/-- Multiplying the Fourier transform of the indicator of `[α, β]` by `2πi w` gives the difference
`𝐞 (-α w) - 𝐞 (-β w)` of the characters at the end points, for every `w`. -/
theorem two_pi_mul_I_mul_fourier_indicator_Icc_one {α β : ℝ} (hαβ : α ≤ β) (w : ℝ) :
    (2 * π * I * w) * 𝓕 ((Icc α β).indicator (1 : ℝ → ℂ)) w =
      (𝐞 (-(α * w)) : ℂ) - 𝐞 (-(β * w)) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hc : (-(2 * π * I * w) : ℂ) ≠ 0 := by simp [hw, Real.pi_ne_zero]
  have harg (x : ℝ) : (↑(-2 * π * x * w) * I : ℂ) = -(2 * π * I * w) * x := by
    push_cast
    ring
  have hchar (x : ℝ) : (𝐞 (-(x * w)) : ℂ) = cexp (-(2 * π * I * w) * x) := by
    rw [Real.fourierChar_apply, ← harg]
    congr 3
    ring
  simp only [fourier_indicator_Icc_eq_intervalIntegral hαβ, Pi.one_apply, smul_eq_mul, mul_one,
    harg]
  rw [integral_exp_mul_complex hc, hchar, hchar, div_neg, mul_neg,
    mul_div_cancel₀ _ (neg_ne_zero.1 hc), neg_sub]

end TauCeti

/-- On the frequency band `2π |t| r ≤ 1/2`, the Fourier transform of the indicator of
`(-r, r]` has modulus at least `r`. -/
theorem Real.le_norm_fourier_indicator_Ioc {r t : ℝ}
    (ht : 2 * Real.pi * |t| * r ≤ 1 / 2) :
    r ≤ ‖𝓕 ((Set.Ioc (-r) r).indicator (fun _ ↦ (1 : ℂ))) t‖ := by
  by_cases hr : 0 ≤ r
  swap
  · exact (le_of_not_ge hr).trans (norm_nonneg _)
  have hind : (Set.Ioc (-r) r).indicator (fun _ ↦ (1 : ℂ)) =ᵐ[volume]
      (Set.Icc (-r) r).indicator (1 : ℝ → ℂ) :=
    indicator_ae_eq_of_ae_eq_set Ioc_ae_eq_Icc
  rw [Real.fourier_congr_ae hind, TauCeti.norm_fourier_indicator_Icc_one (by linarith),
    sub_neg_eq_add, ← two_mul]
  have hlen : 0 ≤ 2 * r := by positivity
  have hband : |π * (2 * r) * t| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ π * (2 * r))]
    calc
      π * (2 * r) * |t| = 2 * π * |t| * r := by ring
      _ ≤ 1 / 2 := ht
  have hs := (TauCeti.le_sinc_of_abs_le_half hband).trans (le_abs_self _)
  nlinarith only [mul_le_mul_of_nonneg_left hs hlen, hlen]
