/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Localized
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Averaging
import TauCeti.Analysis.Real.Pi.Bounds

/-!
# Randomized reciprocal Haar cutoffs

The reciprocals of the even Haar Fourier cutoff on independently translated and dilated
reference bands have a common randomized multiplier bound, at most nine times the Hilbert
multiplier bound. The constant is independent of the number of bands, their overlap and
their scales. Negative dilations include the negative frequency bands.

This is the smooth-factor estimate used to recover sharp frequency projections from Haar
convolutions in Littlewood–Paley estimates. All inputs are in the inverse Fourier core;
no UMD assumption is needed beyond the stated Hilbert multiplier bound.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Lemmas 5.3.21–5.3.23.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {ι X : Type*} [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {p : ℝ≥0∞} {C : ℝ≥0}

/-- The reciprocal even Haar cutoff on any finite collection of affine reference bands has
randomized bound `9 C` when the Hilbert multiplier has bound `C`. Every band can have its own
translation and nonzero signed dilation. The exponent may be infinity. -/
theorem FourierMultiplierBound.randomized_localized_inv_fourier_shiftCorrelation_haarStep_le
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (u r : ι → ℝ) (hr : ∀ i, r i ≠ 0)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((Ioo (1 / 2 : ℝ) 1).indicator (fun t ↦
        (𝓕 (fun s ↦ ((shiftCorrelation (E := ℝ) haarStep s : ℝ) : ℂ)) t)⁻¹ •
          ContinuousLinearMap.id ℂ X) ((ξ - u i) / r i)) (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      (9 * C : ℝ≥0) * eLpNorm (fun z : ℝ × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  let M : ℝ≥0 := NNReal.mk (Real.pi ^ 2 / 4) (by positivity)
  let K : ℝ≥0 := NNReal.mk (2 * Real.pi) (by positivity)
  have hd {ξ : ℝ} (hξ : ξ ∈ Icc (1 / 2 : ℝ) 1) :=
    differentiableAt_inv_fourier_shiftCorrelation_haarStep hξ
  have hb := h.randomized_localized_affine_le_of_deriv_le (ν := ν) hp
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (fun ξ hξ ↦ (hd hξ).continuousAt.continuousWithinAt)
    (fun ξ hξ ↦ hd (mem_Icc_of_Ioo hξ))
    (M := M) (K := K) (norm_inv_fourier_shiftCorrelation_haarStep_le (by norm_num))
    (fun ξ hξ ↦ norm_deriv_inv_fourier_shiftCorrelation_haarStep_le hξ) u r hr g hg hgp
  refine hb.trans ?_
  gcongr
  rw [← NNReal.coe_le_coe]
  push_cast [M, K]
  norm_num
  nlinarith only [Real.pi_sq_div_four_add_pi_le_nine]

end TauCeti
