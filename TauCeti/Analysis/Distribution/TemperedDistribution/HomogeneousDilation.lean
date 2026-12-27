/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.LinearEquiv
public import TauCeti.Analysis.Distribution.TemperedDistribution.RieszDerivBlock
import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley

/-!
# Homogeneous blocks under dilations

Let `Pⱼ` and `|D|^s Pⱼ`, `j ∈ ℤ`, be the homogeneous Littlewood–Paley blocks built from a bump
function `φ` and their Riesz derivatives, and let `𝓢'_h` be the space of tempered distributions
vanishing at low frequencies, all on a finite-dimensional real inner product space `E`. This file
records how they transform under a dilation `x ↦ c x` with `c > 0`.

The dilate `u (c ·)` has Fourier transform supported on `c` times the support of `𝓕 u`. So the
operators built from `φ`, applied to `u (c ·)`, are the dilates of the operators built from
`φ' = φ (c ·)`, applied to `u`: for every `j`,

`Pⱼ (u (c ·)) = (P'ⱼ u) (c ·)` and `|D|^s Pⱼ (u (c ·)) = c^s (|D|^s P'ⱼ u) (c ·)`,

and `u (c ·)` lies in the space `𝓢'_h` of `φ` exactly when `u` lies in that of `φ'`. When `c` is
a power of `2` the two spaces `𝓢'_h` are equal
(`TemperedDistribution.vanishingAtLowFrequencies_eq_of_two_zpow_smul`).

## Main declarations

* `TemperedDistribution.homogeneousLittlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_of_eq_smul`
  and `TemperedDistribution.rieszDerivBlock_compCLMOfContinuousLinearEquiv_of_eq_smul`: the
  blocks of a dilate and their Riesz derivatives.
* `TemperedDistribution.homogeneousLittlewoodPaleyBlock_compCLMOfContinuousLinearEquiv`: the
  dyadic dilation `x ↦ 2^m x` shifts the homogeneous blocks by `m`.
* `TemperedDistribution.compCLMOfContinuousLinearEquiv_mem_vanishingAtLowFrequencies_iff`:
  dilates of elements of `𝓢'_h`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Definition 1.26
  and Chapter 2.
-/

public section

open Filter Topology
open FourierTransform Distribution
open scoped SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace TemperedDistribution

variable {φ φ' : ContDiffBump (0 : E)}

variable {e : E ≃L[ℝ] E} {c : ℝ}

/-- **The blocks of a dilate.** If `e` is the dilation `x ↦ c x` and `φ' = φ (c ·)`, then the block
`Pⱼ (u (c ·))` built from `φ` is the dilate `(P'ⱼ u) (c ·)` of the block built from `φ'`. -/
theorem homogeneousLittlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_of_eq_smul
    (he : ∀ x, e x = c • x) (hφ : ∀ ξ, φ' ξ = φ (c • ξ)) (j : ℤ) (u : 𝓢'(E, F)) :
    homogeneousLittlewoodPaleyBlock F φ j (compCLMOfContinuousLinearEquiv F e u) =
      compCLMOfContinuousLinearEquiv F e (homogeneousLittlewoodPaleyBlock F φ' j u) := by
  simp only [homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_compCLMOfContinuousLinearEquiv_eq_of_eq_smul he,
    ContDiffBump.littlewoodPaley_smul_eq_of_eq_smul hφ]

variable (φ) in
/-- **The homogeneous blocks under dyadic dilations.** If `e` is the dilation `x ↦ 2^m x`, then the
blocks of the dilate `u ∘ e` are the dilates of the blocks of `u`, shifted by `m`:
`Pⱼ (u ∘ e) = (P_{j-m} u) ∘ e`. -/
theorem homogeneousLittlewoodPaleyBlock_compCLMOfContinuousLinearEquiv {m : ℤ}
    (he : ∀ x, e x = (2 : ℝ) ^ m • x) (j : ℤ) (u : 𝓢'(E, F)) :
    homogeneousLittlewoodPaleyBlock F φ j (compCLMOfContinuousLinearEquiv F e u) =
      compCLMOfContinuousLinearEquiv F e (homogeneousLittlewoodPaleyBlock F φ (j - m) u) := by
  rw [homogeneousLittlewoodPaleyBlock_apply,
    fourierMultiplierCLM_compCLMOfContinuousLinearEquiv_eq_of_eq_smul he,
    homogeneousLittlewoodPaleyBlock_apply]
  congr 3
  ext ξ
  rw [φ.littlewoodPaley_two_zpow_smul]

/-- **The Riesz derivatives of the blocks of a dilate.** If `e` is the dilation `x ↦ c x`, `0 < c`,
and `φ' = φ (c ·)`, then `|D|^s Pⱼ (u (c ·)) = c^s (|D|^s P'ⱼ u) (c ·)`, where `Pⱼ` is built from
`φ` and `P'ⱼ` from `φ'`. -/
theorem rieszDerivBlock_compCLMOfContinuousLinearEquiv_of_eq_smul (he : ∀ x, e x = c • x)
    (hc : 0 < c) (hφ : ∀ ξ, φ' ξ = φ (c • ξ)) (s : ℝ) (j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ s j (compCLMOfContinuousLinearEquiv F e u) =
      ((c ^ s : ℝ) : ℂ) • compCLMOfContinuousLinearEquiv F e (rieszDerivBlock F φ' s j u) := by
  have hsymb : (fun ξ : E ↦
      (((2 * Real.pi * ‖c • ξ‖) ^ s * φ.littlewoodPaley j (c • ξ) : ℝ) : ℂ)) =
        ((c ^ s : ℝ) : ℂ) •
          ⇑(φ'.littlewoodPaleyPiece (TauCeti.contDiffOn_ofReal_two_pi_mul_norm_rpow s) j) := by
    funext ξ
    have h : (2 * Real.pi * ‖c • ξ‖) ^ s = c ^ s * (2 * Real.pi * ‖ξ‖) ^ s := by
      rw [show 2 * Real.pi * ‖c • ξ‖ = c * (2 * Real.pi * ‖ξ‖) by
        rw [norm_smul, Real.norm_of_nonneg hc.le]; ring, Real.mul_rpow hc.le (by positivity)]
    simp only [Pi.smul_apply, φ'.coe_littlewoodPaleyPiece,
      ContDiffBump.littlewoodPaley_smul_eq_of_eq_smul hφ, h, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  rw [rieszDerivBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_compCLMOfContinuousLinearEquiv_eq_of_eq_smul he, hsymb,
    fourierMultiplierCLM_smul (SchwartzMap.hasTemperateGrowth _),
    rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece, smul_apply,
    map_smul]

/-- **Dilates of elements of `𝓢'_h`.** If `e` is the dilation `x ↦ c x` and `φ' = φ (c ·)`, then
`u (c ·)` lies in the space `𝓢'_h` of `φ` exactly when `u` lies in that of `φ'`. -/
theorem compCLMOfContinuousLinearEquiv_mem_vanishingAtLowFrequencies_iff (he : ∀ x, e x = c • x)
    (hφ : ∀ ξ, φ' ξ = φ (c • ξ)) {u : 𝓢'(E, F)} :
    compCLMOfContinuousLinearEquiv F e u ∈ vanishingAtLowFrequencies F φ ↔
      u ∈ vanishingAtLowFrequencies F φ' := by
  have h (a : ℤ) : fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ))
      (compCLMOfContinuousLinearEquiv F e u) = compCLMOfContinuousLinearEquiv F e
        (fourierMultiplierCLM F (fun ξ ↦ (φ' (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) u) := by
    simp only [fourierMultiplierCLM_compCLMOfContinuousLinearEquiv_eq_of_eq_smul he, hφ,
      smul_comm c]
  simp only [mem_vanishingAtLowFrequencies_iff, h]
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · simpa [Function.comp_def] using
      ((compCLMOfContinuousLinearEquiv F e.symm).continuous.tendsto 0).comp hu
  · simpa [Function.comp_def] using
      ((compCLMOfContinuousLinearEquiv F e).continuous.tendsto 0).comp hu

end TemperedDistribution
