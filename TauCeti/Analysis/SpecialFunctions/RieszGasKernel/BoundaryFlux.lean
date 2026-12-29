/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Potential.Extension
import TauCeti.Analysis.Convolution.Measure
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Upper boundary flux of the Caffarelli–Silvestre extension

Suppose the source measure is finite and the exponent is greater than the base
dimension minus two. At positive heights where the potential converges absolutely,
the negative weighted vertical derivative is the convolution of the source with
a dilated kernel. On a finite-dimensional real normed space, the flux is integrable
for any additive Haar measure if the potential converges absolutely almost everywhere
on the slice for that measure.

On a finite-dimensional real inner product space with its canonical volume, the
kernel has mass half the full extension constant. As the height tends to zero from
above, the flux recovers this multiple of the source against bounded continuous tests.
This identifies the source term when comparing the weighted normal derivative with
a fractional Laplacian on the trace plane.

The normalization follows S. Serfaty, *Lectures on Coulomb and Riesz gases*,
arXiv:2407.21194v1, §2.2, equations (2.2.5)–(2.2.6).
-/

public section

noncomputable section

open MeasureTheory Module Filter Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {s y : ℝ} {μ : Measure E} [IsFiniteMeasure μ] {φ : E → ℝ}

private def fluxProfile (s : ℝ) (x : E) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-(s + 2) / 2)

section NormedSpace

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def dilatedFlux (s y : ℝ) (x : E) : ℝ :=
  (y ^ finrank ℝ E)⁻¹ • fluxProfile s (y⁻¹ • x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem boundaryFlux_eq_dilatedFlux (s : ℝ) (x : E) (hy : 0 < y) :
    -(y ^ (s + 1 - finrank ℝ E)) * deriv (fun t ↦ gasKernelExtension s (x, t)) y =
      dilatedFlux s y x := by
  unfold dilatedFlux
  rw [deriv_gasKernelExtension,
    norm_sq_add_sq_rpow_eq_rpow_mul_one_add_norm_smul_sq_rpow hy, fluxProfile, smul_eq_mul,
    show -(s + 2) / 2 = -s / 2 - 1 by ring]
  have hy' : y ^ (s + 1 - finrank ℝ E) * y ^ (2 * (-s / 2 - 1)) * y =
      (y ^ finrank ℝ E)⁻¹ := by
    rw [← Real.rpow_add hy, ← Real.rpow_add_one hy.ne', ← Real.rpow_natCast,
      ← Real.rpow_neg hy.le]
    congr 1
    ring
  rw [← hy']
  ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem boundaryFlux_eq_integral (hy : 0 < y) (x : E)
    (hK : Integrable (fun a ↦ gasKernelExtension s (x - a, y)) μ) :
    -(y ^ (s + 1 - finrank ℝ E)) *
      deriv (fun t ↦ gasKernelExtensionPotential s μ (x, t)) y =
        ∫ a, dilatedFlux s y (x - a) ∂μ := by
  rw [(hasDerivAt_gasKernelExtensionPotential (p := (x, y)) hy.ne' hK).deriv, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun a ↦ boundaryFlux_eq_dilatedFlux s (x - a) hy)

/-- At any positive height where the potential converges absolutely almost everywhere on
the slice, its weighted vertical flux is integrable for the same Haar measure. -/
theorem integrable_boundaryFlux_gasKernelExtensionPotential
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    (hs : (finrank ℝ E : ℝ) - 2 < s) (hy : 0 < y)
    (hK : ∀ᵐ x ∂ρ, Integrable (fun a ↦ gasKernelExtension s (x - a, y)) μ) :
    Integrable (fun x : E ↦ -(y ^ (s + 1 - finrank ℝ E)) *
      deriv (fun t ↦ gasKernelExtensionPotential s μ (x, t)) y) ρ := by
  have hk : Integrable (fluxProfile s) ρ :=
    integrable_rpow_neg_one_add_norm_sq (r := s + 2) (by linarith)
  exact ((hk.inv_pow_finrank_smul_comp_inv_smul y).integral_comp_sub μ).congr
    (hK.mono fun x hx ↦ (boundaryFlux_eq_integral hy x hx).symm)

end NormedSpace

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem integral_fluxProfile (hs : (finrank ℝ E : ℝ) - 2 < s) :
    (∫ z : E, fluxProfile s z) = gasKernelExtensionConstant (finrank ℝ E) s / 2 := by
  unfold fluxProfile
  rw [integral_rpow_neg_one_add_norm_sq (by linarith), gasKernelExtensionConstant_def,
    show (s + 2) / 2 = s / 2 + 1 by ring]
  ring

/-- **Upper boundary flux for a finite measure.** If the extension potential converges
absolutely almost everywhere on each sufficiently low positive slice, the negative
weighted vertical derivative converges against every bounded continuous test to half
the full extension constant times the source measure. -/
theorem tendsto_integral_boundaryFlux_gasKernelExtensionPotential
    (hs : (finrank ℝ E : ℝ) - 2 < s)
    (hK : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ᵐ x : E, Integrable (fun a ↦ gasKernelExtension s (x - a, y)) μ)
    (hφ : Continuous φ) (hB : ∃ B : ℝ, ∀ x, ‖φ x‖ ≤ B) :
    Tendsto (fun y : ℝ ↦ ∫ x : E, -(y ^ (s + 1 - finrank ℝ E)) *
        deriv (fun t ↦ gasKernelExtensionPotential s μ (x, t)) y * φ x)
      (𝓝[>] 0) (𝓝 (gasKernelExtensionConstant (finrank ℝ E) s / 2 * ∫ a, φ a ∂μ)) := by
  obtain ⟨B, hB⟩ := hB
  have hk : Integrable (fluxProfile (E := E) s) :=
    integrable_rpow_neg_one_add_norm_sq (r := s + 2) (by linarith)
  have ht := tendsto_integral_integral_sub_smul_of_dilation hk μ hφ hB
  rw [integral_fluxProfile hs, smul_eq_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hK, self_mem_nhdsWithin] with y hy hy'
  refine integral_congr_ae (hy.mono fun x hx ↦ ?_)
  dsimp only
  simp only [boundaryFlux_eq_integral hy' x hx, dilatedFlux, smul_eq_mul]

end TauCeti
