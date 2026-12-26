/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Basic
public import Mathlib.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.LpSpace.Modulation
import TauCeti.Analysis.InnerProductSpace.L2.Star

/-!
# Fourier and conjugation covariance of the short-time Fourier transform

A Fourier transform of both signals rotates the modulus of their coefficient by a
quarter turn. Complex conjugation of both reflects the frequency coordinate.
-/

public section

noncomputable section

open MeasureTheory
open scoped FourierTransform InnerProductSpace

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)

/-- Fourier transformation exchanges time and frequency shifts, introducing the phase from
commuting the resulting modulation and translation. -/
theorem fourier_shift (z : E × E) (f : H) :
    𝓕 (shift z f) = (Real.fourierChar ⟪z.2, z.1⟫_ℝ : ℂ) • shift (z.2, -z.1) (𝓕 f) := by
  have ht (x : E) (u : H) : Measure.translateLp volume 2 (-x) u = shift (x, 0) u := by
    apply Lp.ext
    filter_upwards [Measure.coeFn_translateLp (-x) u, coeFn_shift (x, 0) u] with t h₁ h₂
    simp [h₁, h₂, sub_eq_add_neg]
  have hm : 𝓕 (shift z f) =
      Measure.translateLp volume 2 (-z.2) (𝓕 (Measure.translateLp volume 2 (-z.1) f)) := by
    apply Lp.fourier_eq_translateLp_of_ae_eq_fourierChar_smul
    filter_upwards [coeFn_shift z f, Measure.coeFn_translateLp (-z.1) f] with t h₁ h₂
    simp [h₁, h₂, sub_eq_add_neg, real_inner_comm t z.2]
  have hf : 𝓕 (Measure.translateLp volume 2 (-z.1) f) = shift (0, -z.1) (𝓕 f) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_fourier_translateLp (-z.1) f, coeFn_shift (0, -z.1) (𝓕 f)]
      with t h₁ h₂
    simp [h₁, h₂, real_inner_comm t z.1]
  rw [hm, hf, ht, shift_shift]
  simp

/-- Under simultaneous Fourier transformation the STFT modulus rotates by a quarter turn. -/
theorem norm_stft_fourier_fourier (g f : H) (z : E × E) :
    ‖stft (𝓕 g) (𝓕 f) z‖ = ‖stft g f (-z.2, z.1)‖ := by
  rw [stft_apply, stft_apply, ← Lp.inner_fourier_eq (shift _ g) f, fourier_shift]
  simp [inner_smul_left]

/-- Conjugation changes the sign of the modulation frequency. -/
theorem star_shift (z : E × E) (f : H) :
    star (shift z f) = shift (z.1, -z.2) (star f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (shift z f), coeFn_shift z f,
    coeFn_shift (z.1, -z.2) (star f),
    (measurePreserving_sub_right volume z.1).quasiMeasurePreserving.ae (Lp.coeFn_star f)]
    with t h₁ h₂ h₃ h₄
  simp [h₁, h₂, h₃, h₄, AddChar.map_neg_eq_inv, mul_comm]

/-- Conjugating both arguments reflects the STFT modulus in frequency. -/
theorem norm_stft_star_star (g f : H) (z : E × E) :
    ‖stft (star g) (star f) z‖ = ‖stft g f (z.1, -z.2)‖ := by
  have h := star_shift (z.1, -z.2) g
  simp only [neg_neg, Prod.mk.eta] at h
  rw [stft_apply, stft_apply, ← h, Lp.inner_star_star, norm_inner_symm]

/-- The STFT has the same extended `Lᵖ` norm after Fourier transforming both signals. -/
@[simp] theorem eLpNorm_stft_fourier_fourier (g f : H) (p : ENNReal) :
    eLpNorm (stft (𝓕 g) (𝓕 f)) p volume = eLpNorm (stft g f) p volume := by
  have hr : MeasurePreserving (fun z : E × E ↦ (-z.2, z.1)) volume volume :=
    ((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)).comp
      Measure.measurePreserving_swap
  rw [← eLpNorm_norm _ (continuous_stft _ _).aestronglyMeasurable,
    ← eLpNorm_norm (stft g f) (continuous_stft _ _).aestronglyMeasurable]
  simp_rw [norm_stft_fourier_fourier]
  exact eLpNorm_comp_measurePreserving (continuous_stft g f).norm.aestronglyMeasurable hr

/-- The STFT has the same extended `Lᵖ` norm after conjugating both signals. -/
@[simp] theorem eLpNorm_stft_star_star (g f : H) (p : ENNReal) :
    eLpNorm (stft (star g) (star f)) p volume = eLpNorm (stft g f) p volume := by
  have hr : MeasurePreserving (fun z : E × E ↦ (z.1, -z.2)) volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  rw [← eLpNorm_norm _ (continuous_stft _ _).aestronglyMeasurable,
    ← eLpNorm_norm (stft g f) (continuous_stft _ _).aestronglyMeasurable]
  simp_rw [norm_stft_star_star]
  exact eLpNorm_comp_measurePreserving (continuous_stft g f).norm.aestronglyMeasurable hr

@[simp] theorem integrable_stft_fourier_fourier_iff (g f : H) :
    Integrable (stft (𝓕 g) (𝓕 f)) ↔ Integrable (stft g f) := by
  simp only [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_ne_zero one_ne_zero,
    eLpNorm_stft_fourier_fourier]

@[simp] theorem integrable_stft_star_star_iff (g f : H) :
    Integrable (stft (star g) (star f)) ↔ Integrable (stft g f) := by
  simp only [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_ne_zero one_ne_zero,
    eLpNorm_stft_star_star]

end TauCeti.TimeFrequencyAnalysis
