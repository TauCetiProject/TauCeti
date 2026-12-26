/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Potential
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Upper boundary flux of the Caffarelli–Silvestre extension

Suppose the source measure is finite and the exponent is greater than the base
dimension minus two. At positive heights where the potential converges absolutely,
the negative weighted vertical derivative is the convolution of the source with
a dilated kernel of mass half the full extension constant.

The flux therefore recovers the source against bounded continuous tests as the
height tends to zero from above. This identifies the source term when comparing
the weighted normal derivative with a fractional Laplacian on the trace plane.

The normalization follows S. Serfaty, *Lectures on Coulomb and Riesz gases*,
arXiv:2407.21194v1, §2.2, equations (2.2.5)–(2.2.6).
-/

public section

noncomputable section

open MeasureTheory Module Filter Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {s y : ℝ} {μ : Measure E} [IsFiniteMeasure μ] {φ : E → ℝ}

private def fluxProfile (s : ℝ) (x : E) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-(s + 2) / 2)

private def dilatedFlux (s y : ℝ) (x : E) : ℝ :=
  (y ^ finrank ℝ E)⁻¹ • fluxProfile s (y⁻¹ • x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem boundaryFlux_eq_dilatedFlux (s : ℝ) (x : E) (hy : 0 < y) :
    -(y ^ (s + 1 - finrank ℝ E)) * deriv (fun t ↦ gasKernelExtension s (x, t)) y =
      dilatedFlux s y x := by
  unfold dilatedFlux
  have hsq : ‖x‖ ^ 2 + y ^ 2 = y ^ 2 * (1 + ‖y⁻¹ • x‖ ^ 2) := by
    rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hy.le, inv_pow,
      mul_add, mul_one, mul_inv_cancel_left₀ (pow_ne_zero 2 hy.ne'), add_comm]
  rw [deriv_gasKernelExtension, hsq, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hy.le, fluxProfile, smul_eq_mul,
    show -(s + 2) / 2 = -s / 2 - 1 by ring]
  have hy' : y ^ (s + 1 - finrank ℝ E) * y ^ ((2 : ℕ) * (-s / 2 - 1)) * y =
      (y ^ finrank ℝ E)⁻¹ := by
    rw [← Real.rpow_add hy, ← Real.rpow_add_one hy.ne', ← Real.rpow_natCast,
      ← Real.rpow_neg hy.le]
    congr 1
    push_cast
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

private theorem integrable_flux_sub (μ : Measure E) [IsFiniteMeasure μ]
    (hk : Integrable (fluxProfile (E := E) s)) (y : ℝ) :
    Integrable (fun p : E × E ↦ dilatedFlux s y (p.2 - p.1)) (μ.prod volume) := by
  have hi := hk.inv_pow_finrank_smul_comp_inv_smul y
  exact (measurePreserving_prod_sub μ volume).integrable_comp_of_integrable (hi.comp_snd μ)

/-- At any positive height where the potential converges absolutely almost everywhere on
the slice, its weighted vertical flux is integrable on the base. -/
theorem integrable_boundaryFlux_gasKernelExtensionPotential
    (hs : (finrank ℝ E : ℝ) - 2 < s) (hy : 0 < y)
    (hK : ∀ᵐ x : E, Integrable (fun a ↦ gasKernelExtension s (x - a, y)) μ) :
    Integrable (fun x : E ↦ -(y ^ (s + 1 - finrank ℝ E)) *
      deriv (fun t ↦ gasKernelExtensionPotential s μ (x, t)) y) := by
  have hk : Integrable (fluxProfile (E := E) s) :=
    integrable_rpow_neg_one_add_norm_sq (r := s + 2) (by linarith)
  exact (integrable_flux_sub μ hk y).integral_prod_right.congr
    (hK.mono fun x hx ↦ (boundaryFlux_eq_integral hy x hx).symm)

-- Moving the translation onto the test lets us apply the dilation theorem to a
-- single bounded continuous function, even when the source measure has atoms.
private theorem integral_boundaryFlux_eq_integral (hk : Integrable (fluxProfile (E := E) s))
    (hy : 0 < y) (hK : ∀ᵐ x : E, Integrable (fun a ↦ gasKernelExtension s (x - a, y)) μ)
    (hφ : Continuous φ) {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) :
    (∫ x : E, -(y ^ (s + 1 - finrank ℝ E)) *
      deriv (fun t ↦ gasKernelExtensionPotential s μ (x, t)) y * φ x) =
        ∫ z : E, dilatedFlux s y z * ∫ a, φ (z + a) ∂μ := by
  have hi : Integrable (Function.uncurry fun a x ↦ dilatedFlux s y (x - a) * φ x)
      (μ.prod volume) := (integrable_flux_sub μ hk y).mul_bdd
    (hφ.comp continuous_snd).aestronglyMeasurable (ae_of_all _ fun p ↦ hB p.2)
  have hj : Integrable (Function.uncurry fun a z ↦ dilatedFlux s y z * φ (z + a))
      (μ.prod volume) :=
    ((hk.inv_pow_finrank_smul_comp_inv_smul y).comp_snd μ).mul_bdd
      (hφ.comp (continuous_snd.add continuous_fst)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ hB _)
  refine Eq.trans ?_ ((integral_integral_swap hi).symm.trans ?_)
  · refine integral_congr_ae (hK.mono fun x hx ↦ ?_)
    dsimp only
    rw [boundaryFlux_eq_integral hy x hx, integral_mul_const]
  · simp_rw [← integral_const_mul]
    rw [← integral_integral_swap hj]
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    dsimp only
    rw [← integral_add_right_eq_self (fun x ↦ dilatedFlux s y (x - a) * φ x) a]
    simp only [add_sub_cancel_right]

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
  let g : E → ℝ := fun z ↦ ∫ a, φ (z + a) ∂μ
  have hg : Continuous g := continuous_of_dominated
    (fun z ↦ (hφ.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    (fun z ↦ ae_of_all _ fun a ↦ hB (z + a)) (integrable_const B)
    (ae_of_all _ fun a ↦ hφ.comp (continuous_id.add continuous_const))
  have hgB : ∀ᵐ z ∂volume, ‖g z‖ ≤ B * μ.real Set.univ :=
    ae_of_all _ fun z ↦ norm_integral_le_of_norm_le_const (ae_of_all _ fun a ↦ hB (z + a))
  have hk : Integrable (fluxProfile (E := E) s) :=
    integrable_rpow_neg_one_add_norm_sq (r := s + 2) (by linarith)
  have ht := tendsto_integral_comp_inv_smul_smul hk hg.aestronglyMeasurable hgB hg.continuousAt
  have hg₀ : g 0 = ∫ a, φ a ∂μ := by simp [g]
  rw [integral_fluxProfile hs, smul_eq_mul, hg₀] at ht
  refine ht.congr' ?_
  filter_upwards [hK, self_mem_nhdsWithin] with y hy hy'
  simpa only [dilatedFlux, smul_eq_mul, g] using
    (integral_boundaryFlux_eq_integral hk hy' hy hφ hB).symm

end TauCeti
