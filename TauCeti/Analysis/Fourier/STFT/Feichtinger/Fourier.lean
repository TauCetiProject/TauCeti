/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Feichtinger
public import TauCeti.Analysis.Fourier.STFT.Covariance
public import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Symmetries of Feichtinger's algebra

Fourier transformation rotates the modulus of the short-time Fourier transform by a
quarter turn, and complex conjugation reflects its frequency coordinate. Both operations
fix the unit Gaussian and thus preserve the norm on Feichtinger's algebra. The square of
the Fourier isometry is parity.

See Jakobsen, *On a (no longer) new Segal algebra*, §4.
-/

public section

noncomputable section

open MeasureTheory FourierTransform

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "γ" => SchwartzMap.toLp (unitGaussian E) 2 (volume : Measure E)
local notation "S₀" => FeichtingerAlgebra E

/-- The Gaussian STFT modulus of the Fourier transform at `(x,ω)` equals that of the
original function at `(-ω,x)`. -/
theorem norm_stft_unitGaussian_fourier (f : H) (z : E × E) :
    ‖stft γ (𝓕 f) z‖ = ‖stft γ f (-z.2, z.1)‖ := by
  simpa only [fourier_toLp_unitGaussian] using norm_stft_fourier_fourier γ f z

/-- Fourier transformation preserves integrability of the Gaussian coefficient. -/
@[simp] theorem integrable_stft_unitGaussian_fourier_iff (f : H) :
    Integrable (stft γ (𝓕 f)) ↔ Integrable (stft γ f) := by
  have h := eLpNorm_stft_fourier_fourier γ f 1
  rw [fourier_toLp_unitGaussian] at h
  simp only [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_ne_zero one_ne_zero, h]

@[simp] theorem integrable_stft_unitGaussian_fourierInv_iff (f : H) :
    Integrable (stft γ (𝓕⁻ f)) ↔ Integrable (stft γ f) := by
  simpa only [fourier_fourierInv_eq] using
    (integrable_stft_unitGaussian_fourier_iff (𝓕⁻ f)).symm

namespace FeichtingerAlgebra

private theorem norm_eq_eLpNorm_stft (f : S₀) :
    ‖f‖ = (eLpNorm (stft γ f.toL2) 1 volume).toReal := by
  rw [← norm_toL1 f, Lp.norm_def, eLpNorm_congr_ae (coeFn_toL1 f)]

/-- The Fourier transform as an isometric automorphism of Feichtinger's algebra. -/
def fourier : S₀ ≃ₗᵢ[ℂ] S₀ where
  toFun f := ⟨𝓕 f.toL2, by simpa using f.toL2_mem⟩
  invFun f := ⟨𝓕⁻ f.toL2, by simpa using f.toL2_mem⟩
  left_inv f := toL2_injective (fourierInv_fourier_eq f.toL2)
  right_inv f := toL2_injective (fourier_fourierInv_eq f.toL2)
  map_add' f g := toL2_injective (by simp)
  map_smul' c f := toL2_injective (by simp [fourier_smul])
  norm_map' f := by
    rw [norm_eq_eLpNorm_stft, norm_eq_eLpNorm_stft f]
    have h := eLpNorm_stft_fourier_fourier γ f.toL2 1
    rw [fourier_toLp_unitGaussian] at h
    exact congrArg ENNReal.toReal h

@[simp] theorem toL2_fourier (f : S₀) : (fourier f).toL2 = 𝓕 f.toL2 := (rfl)

@[simp] theorem toL2_fourier_symm (f : S₀) : (fourier.symm f).toL2 = 𝓕⁻ f.toL2 := (rfl)

/-- Parity reflects a signal across the origin. It is the square of the Fourier transform. -/
def parity : S₀ ≃ₗᵢ[ℂ] S₀ := fourier.trans fourier

theorem parity_apply (f : S₀) : parity f = fourier (fourier f) := (rfl)

/-- Parity acts by reflection on any representative, almost everywhere. -/
theorem coeFn_toL2_parity (f : S₀) :
    ⇑(parity f).toL2 =ᵐ[volume] fun t ↦ f.toL2 (-t) := by
  rw [parity_apply, toL2_fourier, toL2_fourier]
  exact Lp.coeFn_fourier_fourier _

@[simp] theorem parity_parity (f : S₀) : parity (parity f) = f := by
  apply toL2_injective
  apply Lp.ext
  filter_upwards [coeFn_toL2_parity (parity f),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (coeFn_toL2_parity f)]
      with t h₁ h₂
  rw [h₁, h₂, neg_neg]

@[simp] theorem parity_symm : (parity (E := E)).symm = parity := by
  ext1 f
  rw [LinearIsometryEquiv.symm_apply_eq, parity_parity]

end FeichtingerAlgebra

/-- Complex conjugation preserves integrability of the Gaussian coefficient. -/
@[simp] theorem integrable_stft_unitGaussian_star_iff (f : H) :
    Integrable (stft γ (star f)) ↔ Integrable (stft γ f) := by
  have h := eLpNorm_stft_star_star γ f 1
  rw [star_toLp_unitGaussian] at h
  simp only [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_ne_zero one_ne_zero, h]

namespace FeichtingerAlgebra

/-- Complex conjugation of the underlying signal. -/
instance : Star S₀ :=
  ⟨fun f ↦ ⟨star f.toL2, by simpa using f.toL2_mem⟩⟩

@[simp] theorem toL2_star (f : S₀) : (star f).toL2 = star f.toL2 := (rfl)

instance : StarAddMonoid S₀ where
  star_involutive f := toL2_injective (by simp)
  star_add f g := toL2_injective (by simp)

instance : StarModule ℂ S₀ where
  star_smul c f := toL2_injective (by simp)

/-- Conjugation preserves the norm of Feichtinger's algebra. -/
instance : NormedStarGroup S₀ where
  norm_star_le f := by
    rw [norm_eq_eLpNorm_stft, norm_eq_eLpNorm_stft f, toL2_star]
    have h := eLpNorm_stft_star_star γ f.toL2 1
    rw [star_toLp_unitGaussian] at h
    exact le_of_eq (congrArg ENNReal.toReal h)

@[simp] theorem fourier_unitGaussian : fourier (unitGaussian E) = unitGaussian E := by
  apply toL2_injective
  simp

@[simp] theorem fourier_symm_unitGaussian : fourier.symm (unitGaussian E) = unitGaussian E := by
  rw [LinearIsometryEquiv.symm_apply_eq, fourier_unitGaussian]

@[simp] theorem star_unitGaussian : star (unitGaussian E) = unitGaussian E := by
  apply toL2_injective
  simp

@[simp] theorem parity_unitGaussian : parity (unitGaussian E) = unitGaussian E := by
  simp [parity_apply]

end FeichtingerAlgebra

end TauCeti.TimeFrequencyAnalysis
