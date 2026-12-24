/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Moyal
public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.STFT.Ambiguity
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

/-!
# Change of window for the short-time Fourier transform

Moyal orthogonality bounds the modulus of a short-time Fourier transform by a convolution.
For a nonzero reference window `u` with integrable self-coefficient, `integrable_stft_iff`
tests integrability of the cross-coefficient of two nonzero signals by testing both
against `u`.

See Faulhuber, *Time-Frequency Analysis*, (8.4) and Lemma 8.19, and Jakobsen,
*On a (no longer) new Segal algebra*, Propositions 4.5 and 4.10.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped InnerProductSpace Convolution

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)

/-- Interchanging signal and window reflects the modulus of the coefficient. -/
theorem norm_stft_eq_norm_stft_neg (g f : H) (z : E × E) :
    ‖stft g f z‖ = ‖stft f g (-z)‖ := by
  rw [← norm_ambiguity, ← norm_ambiguity, ← conj_ambiguity, Complex.norm_conj]

/-- The integral of the modulus is symmetric in signal and window. -/
theorem integral_norm_stft_comm (g f : H) :
    (∫ z, ‖stft g f z‖) = ∫ z, ‖stft f g z‖ := by
  have : (volume : Measure (E × E)).IsNegInvariant := isNegInvariant_volume_prod
  simp_rw [norm_stft_eq_norm_stft_neg g f]
  exact integral_neg_eq_self (fun z ↦ ‖stft f g z‖) volume

variable {g f h u : Lp ℂ 2 (volume : Measure E)}

/-- Integrability of a coefficient is symmetric in signal and window. -/
theorem integrable_stft_comm : Integrable (stft g f) ↔ Integrable (stft f g) := by
  have : (volume : Measure (E × E)).IsNegInvariant := isNegInvariant_volume_prod
  rw [← integrable_norm_iff (continuous_stft g f).aestronglyMeasurable,
    ← integrable_norm_iff (continuous_stft f g).aestronglyMeasurable]
  simp_rw [norm_stft_eq_norm_stft_neg g f]
  exact (Measure.measurePreserving_neg volume).integrable_comp
    (continuous_stft f g).norm.aestronglyMeasurable

@[simp] theorem integrable_stft_zero_left (f : H) : Integrable (stft 0 f) := by
  rw [show stft 0 f = 0 from funext (stft_zero_left f)]
  exact integrable_zero _ _ _

@[simp] theorem integrable_stft_zero_right (g : H) : Integrable (stft g 0) :=
  integrable_stft_comm.mpr (integrable_stft_zero_left g)

/-- The convolution in the change-of-window estimate converges at every point. -/
theorem convolutionExists_norm_stft (g f h u : H) :
    ConvolutionExists (fun z ↦ ‖stft g f z‖) (fun z ↦ ‖stft h u z‖)
      (ContinuousLinearMap.mul ℝ ℝ) volume := by
  have : (volume : Measure (E × E)).IsNegInvariant := isNegInvariant_volume_prod
  exact ConvolutionExists.of_memLp_memLp _ (memLp_stft g f).norm (memLp_stft h u).norm

/-- The pointwise change-of-window bound, without division by the window pairing. -/
theorem norm_inner_mul_norm_stft_le_convolution (g f h u : H) (z : E × E) :
    ‖⟪g, u⟫_ℂ‖ * ‖stft h f z‖ ≤
      ((fun w ↦ ‖stft g f w‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] fun w ↦ ‖stft h u w‖) z := by
  rw [mul_comm, ← norm_mul, stft_apply, ← integral_inner_stft, convolution_mul]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [RCLike.inner_apply, stft_shift, norm_stft_eq_norm_stft_neg u h, neg_sub]

/-- If `⟪g, u⟫ ≠ 0`, integrability of `V_g f` and `V_h u` implies integrability of `V_h f`. -/
theorem integrable_stft_of_inner_ne_zero (hgu : ⟪g, u⟫_ℂ ≠ 0)
    (hgf : Integrable (stft g f)) (hhu : Integrable (stft h u)) : Integrable (stft h f) := by
  rw [← integrable_norm_iff (continuous_stft h f).aestronglyMeasurable,
    ← integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mpr hgu))]
  refine (hgf.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hhu.norm).mono'
    (continuous_const.mul (continuous_stft h f).norm).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun z ↦ by
    simpa only [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
      norm_inner_mul_norm_stft_le_convolution g f h u z

/-- The integrated change-of-window bound for arbitrary analysis and synthesis windows. -/
theorem norm_inner_mul_integral_norm_stft_le (hgf : Integrable (stft g f))
    (hhu : Integrable (stft h u)) :
    ‖⟪g, u⟫_ℂ‖ * (∫ z, ‖stft h f z‖) ≤ (∫ z, ‖stft g f z‖) * ∫ z, ‖stft h u z‖ := by
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun z ↦
    mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (hgf.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hhu.norm)
    (Filter.Eventually.of_forall (norm_inner_mul_norm_stft_le_convolution g f h u))).trans_eq ?_
  exact integral_convolution _ hgf.norm hhu.norm

/-- The STFT of two signals analyzed by a common nonzero window is integrable if both
of their coefficients against that window are integrable. -/
theorem integrable_stft_of_common_window (hu : u ≠ 0) (huf : Integrable (stft u f))
    (hug : Integrable (stft u g)) : Integrable (stft g f) :=
  integrable_stft_of_inner_ne_zero (inner_self_ne_zero.mpr hu) huf (integrable_stft_comm.mp hug)

/-- An integrable coefficient with nonzero window `g` remains integrable when
the new window has an integrable self-coefficient. -/
theorem integrable_stft_of_integrable_stft_self (hg : g ≠ 0)
    (hgf : Integrable (stft g f)) (huu : Integrable (stft u u)) : Integrable (stft u f) := by
  by_cases hu : u = 0
  · simp [hu]
  have h : (∫ z, ‖stft u g z‖ ^ 2) ≠ 0 := by
    rw [integral_norm_stft_sq]
    exact pow_ne_zero _ (mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hg))
  obtain ⟨z, hz⟩ := exists_ne_zero_of_integral_ne_zero h
  have hgz : ⟪g, shift z u⟫_ℂ ≠ 0 := by
    rw [Ne, inner_eq_zero_symm, ← stft_apply]
    exact fun he ↦ hz (by simp [he])
  exact integrable_stft_of_inner_ne_zero hgz hgf ((integrable_stft_shift_iff u u z).mpr huu)

/-- A nonzero reference window with integrable self-coefficient tests both inputs
for integrability of their cross-coefficient, provided neither input is zero. -/
theorem integrable_stft_iff (hf : f ≠ 0) (hg : g ≠ 0) (hu : u ≠ 0)
    (huu : Integrable (stft u u)) :
    Integrable (stft g f) ↔ Integrable (stft u f) ∧ Integrable (stft u g) :=
  ⟨fun hgf ↦ ⟨integrable_stft_of_integrable_stft_self hg hgf huu,
    integrable_stft_of_integrable_stft_self hf (integrable_stft_comm.mp hgf) huu⟩,
    fun h ↦ integrable_stft_of_common_window hu h.1 h.2⟩

end TauCeti.TimeFrequencyAnalysis
