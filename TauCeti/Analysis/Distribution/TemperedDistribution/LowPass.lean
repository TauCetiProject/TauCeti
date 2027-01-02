/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# The low-frequency truncations of the Littlewood–Paley decomposition

The low-frequency truncation `S_{m+1}` of the Littlewood–Paley decomposition of a bump function `φ`
is the Fourier multiplier with symbol `φ (2^{-m} ·)`, which is supported in the closed ball of
radius `2^m φ.rOut`.

The symbol of `S_{m+N+1}` equals `1` on the ball of radius `2^{m+N} φ.rIn`. If `φ.rOut ≤ 2^N φ.rIn`,
this ball contains the support of the symbol of `S_{m+1}`, and so `S_{m+1} S_{m+N+1} = S_{m+1}`
(`TemperedDistribution.littlewoodPaleyLowPass_succ_littlewoodPaleyLowPass`).

More generally, let `χ` be a Schwartz symbol supported in the closed ball of radius `R`, for
instance a smooth cutoff function, and let `ρ > 0`. As `χ` is smooth, the symbol `χ (ρ⁻¹ ·)` is flat
on the sphere of radius `ρ R`, so the part of `χ (ρ⁻¹ D) f` with frequencies close to this sphere is
small. Precisely, for `M : ℕ`, `f ∈ Lᵖ` and `0 < t ≤ 1 / 2`,

`χ (ρ⁻¹ D) f = g + h`, with `‖g‖_p ≤ C t ^ M ‖f‖_p` and
`supp 𝓕 h ⊆ {‖ξ‖ ≤ ρ R / (1 + t)}`,

where `C` depends only on `χ`, `R` and `M`
(`TemperedDistribution.exists_fourierMultiplierCLM_inv_smul_eq_add_and_norm_le`).

This is used for products `χ (ρ⁻¹ D) f · v` in which the spectrum of `v` touches the sphere of
radius `ρ R`. The low frequencies of such a product only see the part `g`, and hence are small.

The corresponding decomposition of the symbol is
`SchwartzMap.exists_eq_add_integral_norm_fourierInv_le_of_support_subset`; the `L¹` norm of the
kernel of a symbol does not change under dilation.
-/

public section

noncomputable section

open MeasureTheory Metric Distribution FourierTransform
open scoped ENNReal Pointwise SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TemperedDistribution

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **A low-frequency truncation absorbs a wider one.** If `φ.rOut ≤ 2^N φ.rIn`, then
`S_{m+1} S_{m+N+1} u = S_{m+1} u`. -/
theorem littlewoodPaleyLowPass_succ_littlewoodPaleyLowPass (φ : ContDiffBump (0 : E)) {N : ℕ}
    (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (m : ℕ) (u : 𝓢'(E, F)) :
    littlewoodPaleyLowPass F φ (m + 1) (littlewoodPaleyLowPass F φ (m + N + 1) u) =
      littlewoodPaleyLowPass F φ (m + 1) u := by
  simp only [littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM]
  have hm : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [← φ.coe_lowPassSchwartz hm]
  refine fourierMultiplierCLM_fourierMultiplierCLM_inv_smul_of_support_subset φ (by positivity)
    (φ.lowPassSchwartz hm).hasTemperateGrowth
      ((φ.support_lowPassSchwartz_subset hm).trans (closedBall_subset_closedBall ?_)) u
  rw [abs_of_pos (by positivity), pow_add, mul_assoc]
  gcongr

variable [CompleteSpace F]

/-- **Low-frequency truncations near the edge of their spectrum.** Let `χ` be a Schwartz symbol
supported in the closed ball of radius `R`, and let `M` be a natural number. There is `C ≥ 0`,
depending only on `χ`, `R` and `M`, with the following property. For `1 ≤ p ≤ ∞`, `f ∈ Lᵖ`, `ρ > 0`
and `0 < t ≤ 1 / 2`, the truncation `χ (ρ⁻¹ D) f` is a sum `g + h` of two `Lᵖ` functions, where
`‖g‖_p ≤ C t ^ M ‖f‖_p` and the Fourier transform of `h` vanishes outside the closed ball of radius
`ρ R / (1 + t)`, which is smaller than the ball of radius `ρ R` carrying the spectrum of
`χ (ρ⁻¹ D) f`. -/
theorem exists_fourierMultiplierCLM_inv_smul_eq_add_and_norm_le (χ : 𝓢(E, ℂ)) {R : ℝ}
    (hχ : Function.support χ ⊆ closedBall 0 R) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {ρ : ℝ}, 0 < ρ →
      ∀ (f : Lp F p (volume : Measure E)) (t : ℝ), 0 < t → t ≤ 1 / 2 →
      ∃ g h : Lp F p (volume : Measure E),
        fourierMultiplierCLM F (fun ξ ↦ χ (ρ⁻¹ • ξ)) (f : 𝓢'(E, F)) =
          ((g + h : Lp F p volume) : 𝓢'(E, F)) ∧
          ‖g‖ ≤ C * t ^ M * ‖f‖ ∧
          IsVanishingOn (𝓕 (h : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (ρ * (R / (1 + t))))ᶜ := by
  obtain ⟨C, hC, hsplit⟩ :=
    χ.exists_eq_add_integral_norm_fourierInv_le_of_support_subset hχ M
  refine ⟨C, hC, fun {p} _ {ρ} hρ f t ht ht' ↦ ?_⟩
  obtain ⟨σ, τ, hστ, hσ, hτ⟩ := hsplit t ht ht'
  have hρ' : ρ⁻¹ ≠ 0 := inv_ne_zero hρ.ne'
  -- Rescale the decomposition of the symbol `χ` to the frequency `ρ`.
  obtain ⟨g, hg, hgn⟩ := exists_fourierMultiplierCLM_comp_smul_eq_and_norm_le σ hρ' f
  obtain ⟨h, hh, -⟩ := exists_fourierMultiplierCLM_comp_smul_eq_and_norm_le τ hρ' f
  rw [← SchwartzMap.coe_dilate _ hρ'] at hg hh
  refine ⟨g, h, ?_, hgn.trans (by gcongr), ?_⟩
  · have hsym : (fun ξ ↦ χ (ρ⁻¹ • ξ)) = ⇑(σ.dilate hρ') + ⇑(τ.dilate hρ') := by
      ext ξ
      simp [hστ]
    rw [hsym, fourierMultiplierCLM_add (σ.dilate hρ').hasTemperateGrowth
      (τ.dilate hρ').hasTemperateGrowth, add_apply, hg, hh, Lp.toTemperedDistribution_add]
  · have hτρ : Function.support (τ.dilate hρ') ⊆ closedBall 0 (ρ * (R / (1 + t))) := by
      rw [SchwartzMap.support_dilate, inv_inv]
      refine (Set.smul_set_mono hτ).trans_eq ?_
      rw [smul_closedBall' hρ.ne', smul_zero, Real.norm_of_nonneg hρ.le]
    rw [← hh]
    refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) _
    exact Function.notMem_support.1 fun h ↦ hξ (hτρ h)

end TemperedDistribution
