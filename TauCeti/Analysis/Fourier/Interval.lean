/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Fourier transforms of interval cutoffs

An interval integral against the Fourier kernel gives the transform of a function
extended by zero outside a closed interval. Pairing opposite frequencies gives
an interval integral against a cosine.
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

end TauCeti
