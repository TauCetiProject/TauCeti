/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Potential.Extension
import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Translate
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Caffarelli–Silvestre identity for a finite measure

The extension potential of a finite measure on the trace plane has negative weighted
divergence equal to that measure times the point-source constant. The weight is
`|y| ^ (s + 1 - d)` in base dimension `d`. We test against compactly supported `C¹`
functions on the whole product space, so both half-spaces contribute.

We assume absolute convergence of the potential almost everywhere. This distinguishes
a genuine potential from the zero value of the Bochner integral at divergence.
The identity extends `div_weight_grad_gasKernel` by integrating the translated
point-source pairing against the measure.

See S. Serfaty, *Lectures on Coulomb and Riesz gases*, arXiv:2407.21194v1, (2.2.5)–(2.2.6).
-/

public section

open MeasureTheory Module Set

namespace TauCeti

open RieszGasKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {s : ℝ} {μ : Measure E} [IsFiniteMeasure μ] {φ : E × ℝ → ℝ}

private theorem pairing_ae_eq_integral (hs : (finrank ℝ E : ℝ) - 2 < s)
    (hK : ∀ᵐ p : E × ℝ, Integrable (fun a ↦ gasKernelExtension s (p.1 - a, p.2)) μ)
    (hφ : ∀ᵐ p, DifferentiableAt ℝ φ p) :
    weightedGradientPairing (s + 1 - finrank ℝ E) (gasKernelExtensionPotential s μ) φ =ᵐ[volume]
      fun p ↦ ∫ a, translatedPairing s φ a p ∂μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- On a zero-dimensional base the sole pole carries the entire mass, even for s < -1.
    have h (p : E × ℝ) : gasKernelExtensionPotential s μ p =
        μ.real univ * gasKernelExtension s p := by
      obtain ⟨x, y⟩ := p
      simp only [gasKernelExtensionPotential_apply, Subsingleton.eq_zero (α := E),
        integral_const, smul_eq_mul]
    refine ae_of_all _ fun p ↦ ?_
    simp only [Subsingleton.eq_zero (α := E), translatedPairing_zero, integral_const,
      smul_eq_mul, weightedGradientPairing_apply, gasKernelExtensionPairing_apply, h,
      deriv_const_mul_field, inner_zero_left, zero_add]
    ring
  have hdim : 1 ≤ (finrank ℝ E : ℝ) := by exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  have hs' : -1 ≤ s := by linarith
  have hplane : ∀ᵐ p : E × ℝ, p.2 ≠ 0 := ae_of_ae_snd (volume.ae_ne (0 : ℝ))
  filter_upwards [hK, hplane, hφ] with p hp hy hd
  rw [weightedGradientPairing_eq_fderiv _ _ hd, integral_translatedPairing_source hs' hy hd,
    (hasGradientAt_gasKernelExtensionPotential (p := p) hy hp).gradient,
    (hasDerivAt_gasKernelExtensionPotential (p := p) hy hp).deriv]

/-- The weighted pairing of a finite measure's extension potential with a compactly
supported `C¹` test is integrable for `d - 2 < s` if the potential converges absolutely a.e. -/
theorem integrable_weightedGradientPairing_gasKernelExtensionPotential
    (hs : (finrank ℝ E : ℝ) - 2 < s)
    (hK : ∀ᵐ p : E × ℝ, Integrable (fun a ↦ gasKernelExtension s (p.1 - a, p.2)) μ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable
      (weightedGradientPairing (s + 1 - finrank ℝ E) (gasKernelExtensionPotential s μ) φ) :=
  (integrable_translatedPairing μ hs hφ hc).integral_prod_right.congr
    (pairing_ae_eq_integral hs hK (ae_of_all _ hφ.differentiable_one)).symm

/-- **Caffarelli–Silvestre identity for a finite measure.** For `d - 2 < s` and an a.e.
absolutely convergent potential, the negative weighted divergence acts on compactly
supported `C¹` tests by integration against the source on the trace plane, with the
same coefficient as for a unit point source. -/
theorem div_weight_grad_gasKernelExtensionPotential (hs : (finrank ℝ E : ℝ) - 2 < s)
    (hK : ∀ᵐ p : E × ℝ, Integrable (fun a ↦ gasKernelExtension s (p.1 - a, p.2)) μ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ p, weightedGradientPairing (s + 1 - finrank ℝ E) (gasKernelExtensionPotential s μ) φ p) =
      gasKernelExtensionConstant (finrank ℝ E) s * ∫ a, φ (a, 0) ∂μ := by
  rw [integral_congr_ae (pairing_ae_eq_integral hs hK (ae_of_all _ hφ.differentiable_one)),
    ← integral_integral_swap (integrable_translatedPairing μ hs hφ hc)]
  simp_rw [integral_translatedPairing hs hφ hc, integral_const_mul]

end TauCeti
