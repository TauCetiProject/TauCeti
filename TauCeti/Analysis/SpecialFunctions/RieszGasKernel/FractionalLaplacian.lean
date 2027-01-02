/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.Fourier.Laplacian.Fractional
public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.FractionalConstant
public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Potential.Pairing
import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Gaussian
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# The fractional Laplacian of the Riesz gas kernel and its potentials

In dimension d ≥ 1 and for -2 < s < d, applying the fractional Laplacian of order
(d - s) / 2 to the gas kernel gives a multiple of the Dirac mass. Convolving with
a compactly supported finite measure gives the same multiple of that measure.
Both statements use the Fourier symbol |2πξ|^(d-s) on real Schwartz tests.

See S. Serfaty, *Lectures on Coulomb and Riesz gases* (2024), equation (1.1.12).
The constant here uses the normalized kernel with a factor of 1/s for s ≠ 0.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Module
open scoped FourierTransform SchwartzMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

namespace RieszGasKernel

omit [Nontrivial E] in
/-- Gaussian pairing at one scale, without any Schwartz assumption on the integrable test. -/
private theorem gaussian_pairing {f : E → ℂ} (hf : Integrable f) {t : ℝ} (ht : 0 < t) :
    ∫ x, exp (-(π * ‖x‖ ^ 2 * t)) • f x =
      t ^ (-((finrank ℝ E : ℝ) / 2)) • ∫ ξ, exp (-(π * ‖ξ‖ ^ 2 / t)) • 𝓕 f ξ := by
  have hb : 0 < ((π / t : ℝ) : ℂ).re := by simpa using div_pos pi_pos ht
  have h := (SchwartzMap.gaussian hb : 𝓢(E, ℂ)).integrable.integral_bilin_fourier_eq hf
    (ContinuousLinearMap.mul ℂ ℂ)
  rw [← SchwartzMap.fourier_coe] at h
  simp only [ContinuousLinearMap.mul_apply', SchwartzMap.fourier_gaussian_pi_div ht,
    SchwartzMap.coe_gaussian_ofReal hb, ← Complex.real_smul, mul_smul] at h
  have he : (fun ξ : E ↦ exp (-(π / t * ‖ξ‖ ^ 2)) • 𝓕 f ξ) =
      fun ξ ↦ exp (-(π * ‖ξ‖ ^ 2 / t)) • 𝓕 f ξ := by
    funext ξ
    ring_nf
  rw [integral_smul, he] at h
  rw [← h, smul_smul, ← rpow_add ht, neg_add_cancel, rpow_zero, one_smul]

/-- The constant obtained by integrating the dual Gaussian against the symbol. -/
private def dualGaussianConstant (α : ℝ) := (2 * π) ^ α * (π ^ (-(α / 2)) * Gamma (α / 2))

private theorem integral_dualGaussian {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(α / 2 + 1)) * exp (-(π * r ^ 2 / t)) * (2 * π * r) ^ α =
      dualGaussianConstant α := by
  rw [integral_mul_const, integral_rpow_mul_exp_neg_pi_div_Ioi hα hr.le,
    mul_rpow (show 0 ≤ 2 * π by positivity) hr.le, rpow_neg hr.le, dualGaussianConstant]
  field_simp

/-- Frequency-side exchange. The singularity of the dual integral is precisely
cancelled by the symbol, before integrating against the Fourier transform. -/
private theorem integral_dual {α : ℝ} (hα : 0 < α) (φ : 𝓢(E, ℝ)) :
    dualGaussianConstant α • (φ 0 : ℂ) = ∫ t in Ioi (0 : ℝ), t ^ (-(α / 2 + 1)) •
      ∫ ξ, exp (-(π * ‖ξ‖ ^ 2 / t)) • φ.fourierFracLaplacian (α / 2) ξ := by
  let K : E → ℝ → ℝ := fun ξ t ↦
    t ^ (-(α / 2 + 1)) * exp (-(π * ‖ξ‖ ^ 2 / t)) * (2 * π * ‖ξ‖) ^ α
  have hi : ∀ᵐ ξ : E, IntegrableOn (K ξ) (Ioi 0) := by
    filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    exact (integrableOn_rpow_mul_exp_neg_div_Ioi (a := α / 2)
      (r := π * ‖ξ‖ ^ 2) (by positivity)
      (mul_pos pi_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hξ)))).mul_const _
  have he : ∀ᵐ ξ : E, ∫ t in Ioi (0 : ℝ), K ξ t = dualGaussianConstant α :=
    (Measure.ae_ne volume 0).mono fun _ h ↦ integral_dualGaussian hα (norm_pos_iff.mpr h)
  have hφ : (φ 0 : ℂ) = ∫ ξ, 𝓕 (φ.postcompCLM Complex.ofRealCLM) ξ := by
    rw [SchwartzMap.integral_fourier_eq]
    rfl
  rw [hφ, ← integral_smul]
  refine (integral_smul_eq_setIntegral_Ioi_integral_smul (K := K)
    (by unfold K; fun_prop) (fun ξ t (ht : 0 < t) ↦ by unfold K; positivity) hi he
    ((𝓕 (φ.postcompCLM Complex.ofRealCLM) : 𝓢(E, ℂ)).integrable.smul _)).trans ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [K, SchwartzMap.fourierFracLaplacian_apply,
    show 2 * (α / 2) = α by ring, mul_smul, integral_smul]

private theorem gaussianConstant_mul_constant (d : ℕ) (s : ℝ) (hs : -2 < s) :
    gaussianConstant s * gasKernelFractionalConstant d s =
      dualGaussianConstant ((d : ℝ) - s) := by
  have hΓ := (Gamma_pos_of_pos (show 0 < (s + 2) / 2 by linarith)).ne'
  rw [gaussianConstant_def, gasKernelFractionalConstant_def]
  unfold dualGaussianConstant
  have hπ : π ^ (-(s / 2)) * π ^ (s - (d : ℝ) / 2) = π ^ (-(((d : ℝ) - s) / 2)) := by
    rw [← rpow_add pi_pos]
    ring_nf
  rw [← hπ]
  field_simp

end RieszGasKernel

open RieszGasKernel

variable {s : ℝ}

private theorem gasKernel_moment (φ : 𝓢(E, ℝ)) :
    0 < s ∨ ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧
      Integrable (fun x ↦ ‖x‖ ^ β * φ.fracLaplacian (((finrank ℝ E : ℝ) - s) / 2) x) := by
  have hd : (1 : ℝ) ≤ finrank ℝ E := by
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  by_cases h : 0 < s
  · exact Or.inl h
  · refine Or.inr ⟨1 / 2 - s, by linarith, by linarith, ?_⟩
    exact φ.integrable_norm_rpow_mul_fracLaplacian (by linarith)
      (.inl (by linarith)) (by linarith)

/-- Absolute convergence of the distributional pairing with the gas kernel. -/
theorem integrable_gasKernel_mul_fracLaplacian
    (hsd : s < finrank ℝ E) (φ : 𝓢(E, ℝ)) :
    Integrable (fun x ↦ (gasKernel s x).toReal *
      φ.fracLaplacian (((finrank ℝ E : ℝ) - s) / 2) x) :=
  integrable_toReal_gasKernel_smul hsd (φ.uniformContinuous_fracLaplacian _).continuous
    (φ.integrable_fracLaplacian (by linarith)) (gasKernel_moment (s := s) φ)

/-- **Fractional Laplacian of the gas kernel.** The point source is recovered on every
real Schwartz test, including for the logarithmic kernel and the growing power kernels. -/
theorem integral_gasKernel_mul_fracLaplacian
    (hs : -2 < s) (hsd : s < finrank ℝ E) (φ : 𝓢(E, ℝ)) :
    (∫ x, (gasKernel s x).toReal * φ.fracLaplacian (((finrank ℝ E : ℝ) - s) / 2) x) =
      gasKernelFractionalConstant (finrank ℝ E) s * φ 0 := by
  let α := (finrank ℝ E : ℝ) - s
  have hα : 0 < α := sub_pos.mpr hsd
  have hσ : 0 < α / 2 := by positivity
  have hfi := φ.integrable_fracLaplacian hσ.le
  have hgi := integrable_gasKernel_mul_fracLaplacian hsd φ
  have h0 := φ.integral_fracLaplacian hσ
  apply mul_left_cancel₀ (gaussianConstant_pos hs).ne'
  have hpair := gaussianConstant_smul_integral_gasKernel_smul
    (f := φ.fracLaplacian (α / 2)) hs
    (fun _ ↦ (Measure.ae_ne volume 0).mono fun _ hx _ ↦ hx) hgi (fun _ ↦ hfi) (fun _ ↦ h0)
  simp only [smul_eq_mul] at hpair
  rw [hpair, ← mul_assoc, gaussianConstant_mul_constant _ _ hs]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_mul, ← Complex.real_smul, integral_dual hα φ]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hf : Integrable (fun x ↦ (φ.fracLaplacian (α / 2) x : ℂ)) := hfi.ofReal
  simp only [Complex.ofReal_mul, ← integral_complex_ofReal, ← Complex.real_smul]
  rw [gaussian_pairing hf ht, φ.fourier_fracLaplacian hσ.le,
    smul_smul, ← rpow_add ht]
  rw [show s / 2 - 1 + -((finrank ℝ E : ℝ) / 2) = -(α / 2 + 1) by unfold α; ring]

variable {μ : Measure E} [IsFiniteMeasure μ]

/-- Absolute convergence of the distributional pairing with a compact source's potential. -/
theorem integrable_gasKernelPotential_mul_fracLaplacian
    (hsd : s < finrank ℝ E)
    (hμ : IsCompact μ.support) (φ : 𝓢(E, ℝ)) :
    Integrable (fun x ↦ gasKernelPotential s μ x *
      φ.fracLaplacian (((finrank ℝ E : ℝ) - s) / 2) x) :=
  integrable_gasKernelPotential_smul hsd hμ (φ.uniformContinuous_fracLaplacian _).continuous
    (φ.integrable_fracLaplacian (by linarith)) (gasKernel_moment (s := s) φ)

/-- **Fractional Laplacian of a gas potential.** The distribution on the base is the
source measure multiplied by the same constant as for a point source. -/
theorem integral_gasKernelPotential_mul_fracLaplacian
    (hs : -2 < s) (hsd : s < finrank ℝ E)
    (hμ : IsCompact μ.support) (φ : 𝓢(E, ℝ)) :
    (∫ x, gasKernelPotential s μ x * φ.fracLaplacian (((finrank ℝ E : ℝ) - s) / 2) x) =
      gasKernelFractionalConstant (finrank ℝ E) s * ∫ a, φ a ∂μ := by
  have hpair := integral_gasKernelPotential_smul hsd hμ
    (φ.uniformContinuous_fracLaplacian _).continuous
    (φ.integrable_fracLaplacian (by linarith)) (gasKernel_moment (s := s) φ)
  simp only [smul_eq_mul] at hpair
  rw [hpair, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  simpa only [SchwartzMap.fracLaplacian_compSubConstCLM,
     SchwartzMap.compSubConstCLM_apply,
    sub_neg_eq_add, zero_add] using
      integral_gasKernel_mul_fracLaplacian hs hsd (φ.compSubConstCLM ℝ (-a))

end TauCeti
