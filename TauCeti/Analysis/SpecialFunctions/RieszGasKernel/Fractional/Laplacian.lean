/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.Fourier.Laplacian.Fractional
public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Fractional.Constant
public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Potential.Pairing
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.RieszDerivative.Symmetry
import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Gaussian
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# The fractional Laplacian of the Riesz gas kernel and its potentials

In dimension d ≥ 1 and for -2 < s < d, applying the fractional Laplacian of order
(d - s) / 2 to the gas kernel gives a multiple of the Dirac mass. Convolving with
a compactly supported finite measure gives the same multiple of that measure.
The Riesz derivative of order `d - s` has symbol `(2π‖ξ‖)^(d-s)`. We first test both
identities against Schwartz functions with values in a complex Banach space, then
recover the real fractional Laplacian by complexification.

See S. Serfaty, *Lectures on Coulomb and Riesz gases* (2024), equation (1.1.12).
The constant here uses the normalized kernel with a factor of 1/s for s ≠ 0.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Module
open scoped FourierTransform SchwartzMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace RieszGasKernel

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
private theorem integral_dual [Nontrivial E] [CompleteSpace F] {α : ℝ} (hα : 0 < α)
    (f : 𝓢(E, F)) :
    dualGaussianConstant α • f 0 = ∫ t in Ioi (0 : ℝ), t ^ (-(α / 2 + 1)) •
      ∫ ξ, exp (-(π * ‖ξ‖ ^ 2 / t)) • ((2 * π * ‖ξ‖) ^ α • 𝓕 f ξ) := by
  let K : E → ℝ → ℝ := fun ξ t ↦
    t ^ (-(α / 2 + 1)) * exp (-(π * ‖ξ‖ ^ 2 / t)) * (2 * π * ‖ξ‖) ^ α
  have hi : ∀ᵐ ξ : E, IntegrableOn (K ξ) (Ioi 0) := by
    filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    exact (integrableOn_rpow_mul_exp_neg_div_Ioi (a := α / 2)
      (r := π * ‖ξ‖ ^ 2) (by positivity)
      (mul_pos pi_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hξ)))).mul_const _
  have he : ∀ᵐ ξ : E, ∫ t in Ioi (0 : ℝ), K ξ t = dualGaussianConstant α :=
    (Measure.ae_ne volume 0).mono fun _ h ↦ integral_dualGaussian hα (norm_pos_iff.mpr h)
  rw [← f.integral_fourier_eq, ← integral_smul]
  refine (integral_smul_eq_setIntegral_Ioi_integral_smul (K := K)
    (by unfold K; fun_prop) (fun ξ t (ht : 0 < t) ↦ by unfold K; positivity) hi he
    ((𝓕 f : 𝓢(E, F)).integrable.smul _)).trans ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [K, mul_smul, integral_smul]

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

/-- For `s ≤ 0`, the moment of order `1/2 - s` controls the kernel at infinity and
lies strictly below the derivative order in positive dimension. -/
private theorem gasKernel_moment (f : 𝓢(E, F)) :
    0 < s ∨ ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧
      Integrable (fun x ↦ ‖x‖ ^ β • f.rieszDeriv ((finrank ℝ E : ℝ) - s) x) := by
  by_cases h : 0 < s
  · exact Or.inl h
  have hβ : 0 < 1 / 2 - s := by linarith
  refine Or.inr ⟨1 / 2 - s, hβ, by linarith, ?_⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim _ (0 : E)]
  have hd : (1 : ℝ) ≤ finrank ℝ E := by
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  refine (integrable_norm_iff ?_).mp ?_
  · exact (measurable_norm.pow_const _).aestronglyMeasurable.smul
      (f.uniformContinuous_rieszDeriv _).continuous.aestronglyMeasurable
  simp only [norm_smul, Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
  exact f.integrable_norm_rpow_mul_norm_rieszDeriv (by linarith) (.inl hβ.le) (by linarith)

/-- Absolute convergence of the gas kernel pairing with a vector-valued Riesz derivative. -/
theorem integrable_gasKernel_smul_rieszDeriv
    (hsd : s < finrank ℝ E) (f : 𝓢(E, F)) :
    Integrable (fun x ↦ (gasKernel s x).toReal • f.rieszDeriv ((finrank ℝ E : ℝ) - s) x) :=
  integrable_toReal_gasKernel_smul hsd (f.uniformContinuous_rieszDeriv _).continuous
    (f.integrable_rieszDeriv (sub_nonneg.mpr hsd.le)) (gasKernel_moment f)

/-- On Schwartz tests with values in a complex Banach space, the Riesz derivative of
order `d - s` of the gas kernel is `κ_{d,s}` times the Dirac mass at zero for `-2 < s < d`. -/
theorem integral_gasKernel_smul_rieszDeriv [Nontrivial E] [CompleteSpace F]
    (hs : -2 < s) (hsd : s < finrank ℝ E) (f : 𝓢(E, F)) :
    (∫ x, (gasKernel s x).toReal • f.rieszDeriv ((finrank ℝ E : ℝ) - s) x) =
      gasKernelFractionalConstant (finrank ℝ E) s • f 0 := by
  let α := (finrank ℝ E : ℝ) - s
  have hα : 0 < α := sub_pos.mpr hsd
  have hi := f.integrable_rieszDeriv hα.le
  have hpair := gaussianConstant_smul_integral_gasKernel_smul (f := f.rieszDeriv α) hs
    (fun _ ↦ (Measure.ae_ne volume 0).mono fun _ hx _ ↦ hx)
    (integrable_gasKernel_smul_rieszDeriv hsd f) (fun _ ↦ hi) (fun _ ↦ f.integral_rieszDeriv hα)
  rw [← smul_right_inj (gaussianConstant_pos hs).ne', hpair, smul_smul,
    gaussianConstant_mul_constant _ _ hs, integral_dual hα f]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [hi.integral_exp_smul_eq_integral_exp_smul_fourier ht,
    f.fourier_rieszDeriv hα.le, smul_smul, ← rpow_add ht]
  rw [show s / 2 - 1 + -((finrank ℝ E : ℝ) / 2) = -(α / 2 + 1) by unfold α; ring]

variable {μ : Measure E} [IsFiniteMeasure μ]

/-- Absolute convergence of the pairing of a compact source's potential with a
vector-valued Riesz derivative. -/
theorem integrable_gasKernelPotential_smul_rieszDeriv
    (hsd : s < finrank ℝ E) (hμ : IsCompact μ.support) (f : 𝓢(E, F)) :
    Integrable (fun x ↦ gasKernelPotential s μ x • f.rieszDeriv ((finrank ℝ E : ℝ) - s) x) :=
  integrable_gasKernelPotential_smul hsd hμ (f.uniformContinuous_rieszDeriv _).continuous
    (f.integrable_rieszDeriv (sub_nonneg.mpr hsd.le)) (gasKernel_moment f)

/-- For `-2 < s < d`, the Riesz derivative of order `d - s` of the potential of a compactly
supported finite measure `μ` on `E` is `κ_{d,s} μ` on vector-valued Schwartz tests.
If the target is incomplete, both Bochner integrals are zero by convention. -/
theorem integral_gasKernelPotential_smul_rieszDeriv [Nontrivial E]
    (hs : -2 < s) (hsd : s < finrank ℝ E) (hμ : IsCompact μ.support) (f : 𝓢(E, F)) :
    (∫ x, gasKernelPotential s μ x • f.rieszDeriv ((finrank ℝ E : ℝ) - s) x) =
      gasKernelFractionalConstant (finrank ℝ E) s • ∫ a, f a ∂μ := by
  by_cases hF : CompleteSpace F
  case neg => simp [integral_of_not_completeSpace hF]
  rw [integral_gasKernelPotential_smul hsd hμ (f.uniformContinuous_rieszDeriv _).continuous
    (f.integrable_rieszDeriv (sub_nonneg.mpr hsd.le)) (gasKernel_moment f), ← integral_smul]
  apply integral_congr_ae
  filter_upwards with a
  simpa only [SchwartzMap.rieszDeriv_compSubConstCLM, SchwartzMap.compSubConstCLM_apply,
    sub_neg_eq_add, zero_add] using
      integral_gasKernel_smul_rieszDeriv hs hsd (f.compSubConstCLM ℂ (-a))

/-- Absolute convergence of the distributional pairing with the gas kernel. -/
theorem integrable_gasKernel_mul_fracLaplacian
    (hsd : s < finrank ℝ E) (φ : 𝓢(E, ℝ)) :
    Integrable (fun x ↦ (gasKernel s x).toReal *
      φ.fracLaplacian (((finrank ℝ E : ℝ) - s) / 2) x) := by
  simpa only [SchwartzMap.fracLaplacian_apply,
    mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    RCLike.smul_re, RCLike.re_to_complex, smul_eq_mul] using
      (integrable_gasKernel_smul_rieszDeriv hsd (φ.postcompCLM Complex.ofRealCLM)).re

/-- **Fractional Laplacian of the gas kernel.** The point source is recovered on every
real Schwartz test, including for the logarithmic kernel and the growing power kernels. -/
theorem integral_gasKernel_mul_fracLaplacian [Nontrivial E]
    (hs : -2 < s) (hsd : s < finrank ℝ E) (φ : 𝓢(E, ℝ)) :
    (∫ x, (gasKernel s x).toReal * φ.fracLaplacian (((finrank ℝ E : ℝ) - s) / 2) x) =
      gasKernelFractionalConstant (finrank ℝ E) s * φ 0 := by
  have h := φ.ofReal_fracLaplacian_eq_rieszDeriv (((finrank ℝ E : ℝ) - s) / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  apply Complex.ofReal_injective
  simpa only [← h, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    Complex.real_smul, ← Complex.ofReal_mul, integral_complex_ofReal] using
      integral_gasKernel_smul_rieszDeriv hs hsd (φ.postcompCLM Complex.ofRealCLM)

/-- Absolute convergence of the distributional pairing with a compact source's potential. -/
theorem integrable_gasKernelPotential_mul_fracLaplacian
    (hsd : s < finrank ℝ E) (hμ : IsCompact μ.support) (φ : 𝓢(E, ℝ)) :
    Integrable (fun x ↦ gasKernelPotential s μ x *
      φ.fracLaplacian (((finrank ℝ E : ℝ) - s) / 2) x) := by
  simpa only [SchwartzMap.fracLaplacian_apply,
    mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    RCLike.smul_re, RCLike.re_to_complex, smul_eq_mul] using
      (integrable_gasKernelPotential_smul_rieszDeriv hsd hμ (φ.postcompCLM Complex.ofRealCLM)).re

/-- **Fractional Laplacian of a gas potential.** For `-2 < s < d` and a compactly supported
finite measure `μ` on `E`, the fractional Laplacian `(-Δ)^((d-s)/2)` of its potential,
tested against real Schwartz functions, is `κ_{d,s} μ`, where `d = dim E` and
`κ_{d,s} = gasKernelFractionalConstant d s`. -/
theorem integral_gasKernelPotential_mul_fracLaplacian [Nontrivial E]
    (hs : -2 < s) (hsd : s < finrank ℝ E)
    (hμ : IsCompact μ.support) (φ : 𝓢(E, ℝ)) :
    (∫ x, gasKernelPotential s μ x * φ.fracLaplacian (((finrank ℝ E : ℝ) - s) / 2) x) =
      gasKernelFractionalConstant (finrank ℝ E) s * ∫ a, φ a ∂μ := by
  have h := φ.ofReal_fracLaplacian_eq_rieszDeriv (((finrank ℝ E : ℝ) - s) / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  apply Complex.ofReal_injective
  simpa only [← h, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    Complex.real_smul, ← Complex.ofReal_mul, integral_complex_ofReal] using
      integral_gasKernelPotential_smul_rieszDeriv hs hsd hμ (φ.postcompCLM Complex.ofRealCLM)

end TauCeti
