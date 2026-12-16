/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Fourier.PeriodicSinc
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Fourier transforms of interval cutoffs

An interval integral against the Fourier kernel gives the transform of a function
extended by zero outside a closed interval. Pairing opposite frequencies gives
an interval integral against a cosine. The transform of the indicator of `[α, β]` itself is
`(β - α) exp (-π i (α + β) w) sinc (π (β - α) w)` (`TauCeti.fourier_indicator_Icc_one`).
For `α ≤ β`, its modulus is `(β - α) |sinc (π (β - α) w)|`
(`TauCeti.norm_fourier_indicator_Icc_one`). The transform of the indicator of `(-r, r]`
has modulus at least `r` on the band `2π |t| r ≤ 1/2` (`Real.le_norm_fourier_indicator_Ioc`).
-/

public section

open Complex MeasureTheory Real Set
open scoped FourierTransform

namespace TauCeti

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
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ β = α + a := ⟨β - α, by linarith, by ring⟩
  have hexp : cexp (-(π * (α + (α + a)) * w : ℝ) * I) =
      cexp (-(2 * π * α * w : ℝ) * I) * cexp (-(π * a * w : ℝ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [add_sub_cancel_left, hexp, fourier_indicator_Icc_eq_intervalIntegral hαβ]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  rcases ha.eq_or_lt with rfl | ha
  · simp
  -- Substitute `x = α + a s`, `s ∈ [0, 1]`, and integrate the exponential.
  have hsplit (s : ℝ) : cexp (↑(-2 * π * (α + a * s) * w) * I) =
      cexp (-(2 * π * α * w : ℝ) * I) * cexp (2 * (-(π * a * w) : ℝ) * I * s) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsub := intervalIntegral.integral_comp_add_mul
    (fun x : ℝ ↦ cexp (↑(-2 * π * x * w) * I)) ha.ne' α (a := 0) (b := 1)
  simp only [mul_zero, add_zero, mul_one, hsplit, intervalIntegral.integral_const_mul,
    Real.integral_exp_two_mul_mul_I_eq_exp_mul_sinc, Real.sinc_neg] at hsub
  rw [eq_inv_smul_iff₀ ha.ne', Complex.real_smul] at hsub
  rw [← hsub]
  push_cast
  ring

/-- The modulus of the Fourier transform of the indicator of `[α, β]` is the interval
length times `|sinc (π (β - α) w)|`. -/
theorem norm_fourier_indicator_Icc_one {α β : ℝ} (hαβ : α ≤ β) (w : ℝ) :
    ‖𝓕 ((Icc α β).indicator (1 : ℝ → ℂ)) w‖ = (β - α) * |Real.sinc (π * (β - α) * w)| := by
  rw [fourier_indicator_Icc_one hαβ, ← Complex.ofReal_sub, ← Complex.ofReal_neg]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hαβ)]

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
