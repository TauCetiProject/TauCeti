/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Wigner
public import TauCeti.Analysis.Distribution.SchwartzSpace.PartialFourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
import TauCeti.Topology.Algebra.Module.Equiv.Prod
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace.Prod
import Mathlib.Tactic.Module

/-!
# Schwartz time-frequency distributions

Multiplying the signal and the conjugate window in separate variables produces a
Schwartz kernel. The STFT, ambiguity and Wigner distributions are its partial Fourier
transforms in three different coordinates. We use the Hilbert product on phase space. Read in
the ordinary product coordinates, the Schwartz STFT is integrable
(`TauCeti.TimeFrequencyAnalysis.integrable_stft_toLp`), with the same `L¹` norm
(`TauCeti.TimeFrequencyAnalysis.integral_norm_stft_toLp`).
With a fixed window the ambiguity function is continuous linear in the signal
(`TauCeti.TimeFrequencyAnalysis.ambiguitySchwartzRightCLM`), and with a fixed window the STFT is
continuous linear in the signal (`TauCeti.TimeFrequencyAnalysis.stftSchwartzLeftCLM`).
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped FourierTransform InnerProductSpace ComplexConjugate

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E]

open SchwartzMap
local notation "Z" => WithLp 2 (E × E)

section Kernels

variable [NormedSpace ℝ E]

/-- The slice kernel `sliceKernel c f g` as a continuous linear map of `f`. -/
private def sliceKernelCLM (c : ℝ) (g : 𝓢(E, ℂ)) : 𝓢(E, ℂ) →L[ℂ] 𝓢(Z, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ ((WithLp.prodContinuousLinearEquiv 2 ℝ E E).trans
    (c • ContinuousLinearMap.id ℝ E).prodSliceCoords) ∘L prodSMulRightCLM (conjCLM g)

private def sliceKernel (c : ℝ) (f g : 𝓢(E, ℂ)) : 𝓢(Z, ℂ) :=
  sliceKernelCLM c g f

private theorem sliceKernel_apply (c : ℝ) (f g : 𝓢(E, ℂ)) (x t : E) :
    sliceKernel c f g (WithLp.toLp 2 (x, t)) =
      f (t + c • x) * conj (g (t + c • x - x)) := by
  simp [sliceKernel, sliceKernelCLM, compCLMOfContinuousLinearEquiv_apply, conjCLM_apply]

private def wignerKernel (f g : 𝓢(E, ℂ)) : 𝓢(Z, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.withLpProdComm 2 ℝ E E).toContinuousLinearEquiv (sliceKernel 2⁻¹ f g)

private theorem wignerKernel_apply (f g : 𝓢(E, ℂ)) (q t : E) :
    wignerKernel f g (WithLp.toLp 2 (q, t)) =
      f (q + (2 : ℝ)⁻¹ • t) * conj (g (q - (2 : ℝ)⁻¹ • t)) := by
  have he : q + (2 : ℝ)⁻¹ • t - t = q - (2 : ℝ)⁻¹ • t := by module
  simp [wignerKernel, compCLMOfContinuousLinearEquiv_apply, sliceKernel_apply, he]

end Kernels

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The short-time Fourier transform as a Schwartz function on phase space. -/
def stftSchwartz (g f : 𝓢(E, ℂ)) : 𝓢(Z, ℂ) := partialFourierSnd (sliceKernel 0 f g)

/-- The Schwartz STFT agrees everywhere with the Hilbert space coefficient. -/
theorem stftSchwartz_apply (g f : 𝓢(E, ℂ)) (x ω : E) :
    stftSchwartz g f (WithLp.toLp 2 (x, ω)) =
      stft (g.toLp 2 volume) (f.toLp 2 volume) (x, ω) := by
  rw [stftSchwartz, coe_partialFourierSnd, Real.partialFourierSnd_apply, stft_eq_fourier]
  apply Real.fourier_congr_ae
  filter_upwards [f.coeFn_toLp two_ne_zero,
    (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae_eq_comp
      (g.coeFn_toLp two_ne_zero)] with t hf hg
  simp only [Function.comp_apply] at hg
  simp [sliceKernel_apply, hf, hg]

/-- The short-time Fourier transform of a Schwartz signal against a Schwartz window is integrable
on phase space: it is the Schwartz function `stftSchwartz g f` on the Hilbert product, read in the
ordinary product coordinates. -/
theorem integrable_stft_toLp (g f : 𝓢(E, ℂ)) :
    Integrable (stft (g.toLp 2 volume) (f.toLp 2 volume)) :=
  (stftSchwartz g f).integrable.comp_toLp_prod.congr
    (.of_forall fun z ↦ stftSchwartz_apply g f z.1 z.2)

/-- The `L¹` norm of the short-time Fourier transform of a Schwartz signal against a Schwartz
window is that of the Schwartz function `stftSchwartz g f` on the Hilbert product. -/
theorem integral_norm_stft_toLp (g f : 𝓢(E, ℂ)) :
    ∫ z, ‖stft (g.toLp 2 volume) (f.toLp 2 volume) z‖ = ∫ w, ‖stftSchwartz g f w‖ := by
  rw [← (WithLp.volume_preserving_toLp E E).integral_comp
    (MeasurableEquiv.toLp 2 (E × E)).measurableEmbedding]
  exact integral_congr_ae (.of_forall fun z ↦ congrArg norm (stftSchwartz_apply g f z.1 z.2).symm)

/-- The Schwartz short-time Fourier transform `f ↦ stftSchwartz g f` with a fixed window `g`, the
left argument, as a continuous linear map of the signal `f`. -/
def stftSchwartzLeftCLM (g : 𝓢(E, ℂ)) : 𝓢(E, ℂ) →L[ℂ] 𝓢(Z, ℂ) :=
  partialFourierSnd ∘L sliceKernelCLM 0 g

/-- The value of `stftSchwartzLeftCLM g` at `f` is `stftSchwartz g f`: both are the partial
Fourier transform of the kernel `sliceKernel 0 f g`. -/
@[simp]
theorem stftSchwartzLeftCLM_apply (g f : 𝓢(E, ℂ)) :
    stftSchwartzLeftCLM g f = stftSchwartz g f := by
  rw [stftSchwartzLeftCLM, stftSchwartz, sliceKernel, ContinuousLinearMap.comp_apply]

/-- The cross-ambiguity function in Schwartz space. -/
def ambiguitySchwartz (f g : 𝓢(E, ℂ)) : 𝓢(Z, ℂ) :=
  partialFourierSnd (sliceKernel 2⁻¹ f g)

/-- The Schwartz ambiguity function agrees everywhere with the centered coefficient. -/
theorem ambiguitySchwartz_apply (f g : 𝓢(E, ℂ)) (x ω : E) :
    ambiguitySchwartz f g (WithLp.toLp 2 (x, ω)) =
      ambiguity (f.toLp 2 volume) (g.toLp 2 volume) (x, ω) := by
  rw [ambiguitySchwartz, coe_partialFourierSnd, Real.partialFourierSnd_apply, ambiguity_eq_fourier]
  apply Real.fourier_congr_ae
  let a := (2 : ℝ)⁻¹ • x
  filter_upwards [(measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp
      (f.coeFn_toLp two_ne_zero),
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
      (g.coeFn_toLp two_ne_zero)] with t hf hg
  have he : t + a - x = t - a := by unfold a; module
  simp only [Function.comp_apply] at hf hg
  simp only [WithLp.toLp_fst, sliceKernel_apply]
  rw [he, hf, hg]

/-- The Schwartz cross-ambiguity function `f ↦ ambiguitySchwartz f g` with a fixed window `g`, the
right argument, as a continuous linear map of the signal `f`. -/
def ambiguitySchwartzRightCLM (g : 𝓢(E, ℂ)) : 𝓢(E, ℂ) →L[ℂ] 𝓢(Z, ℂ) :=
  partialFourierSnd ∘L sliceKernelCLM 2⁻¹ g

/-- The value of `ambiguitySchwartzRightCLM g` at `f` is `ambiguitySchwartz f g`: both are the
partial Fourier transform of the kernel `sliceKernel 2⁻¹ f g`. -/
@[simp]
theorem ambiguitySchwartzRightCLM_apply (g f : 𝓢(E, ℂ)) :
    ambiguitySchwartzRightCLM g f = ambiguitySchwartz f g := by
  rw [ambiguitySchwartzRightCLM, ambiguitySchwartz, sliceKernel, ContinuousLinearMap.comp_apply]

/-- The cross-Wigner distribution in Schwartz space. -/
def wignerSchwartz (f g : 𝓢(E, ℂ)) : 𝓢(Z, ℂ) :=
  partialFourierSnd (wignerKernel f g)

/-- The Schwartz and L² definitions of the Wigner distribution agree pointwise. -/
theorem wignerSchwartz_apply (f g : 𝓢(E, ℂ)) (q p : E) :
    wignerSchwartz f g (WithLp.toLp 2 (q, p)) =
      wigner (f.toLp 2 volume) (g.toLp 2 volume) (q, p) := by
  rw [wignerSchwartz, coe_partialFourierSnd, Real.partialFourierSnd_apply, wigner_eq_fourier]
  apply Real.fourier_congr_ae
  have h := wigner_slice_congr (f.coeFn_toLp two_ne_zero volume)
    (g.coeFn_toLp two_ne_zero volume) q
  simp only [WithLp.toLp_fst, wignerKernel_apply]
  exact h.symm

/-- On Schwartz inputs the full Fourier transform at the quarter turn of a
phase point takes the Wigner distribution to the ambiguity function. -/
theorem fourier_wignerSchwartz (f g : 𝓢(E, ℂ)) (x ω : E) :
    𝓕 (wignerSchwartz f g) (WithLp.toLp 2 (ω, -x)) =
      ambiguitySchwartz f g (WithLp.toLp 2 (x, ω)) := by
  rw [fourier_eq_partialFourierFst_partialFourierSnd, coe_partialFourierFst,
    Real.partialFourierFst_apply, ambiguitySchwartz, wignerSchwartz]
  simp_rw [partialFourierSnd_partialFourierSnd]
  simp [Real.partialFourierSnd_apply, wignerKernel, compCLMOfContinuousLinearEquiv_apply]

end TauCeti.TimeFrequencyAnalysis
