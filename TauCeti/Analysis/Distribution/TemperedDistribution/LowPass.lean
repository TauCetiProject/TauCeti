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
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicPartition
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# The low-frequency truncations of the Littlewood–Paley decomposition

The low-frequency truncation `S_{m+1}` of the Littlewood–Paley decomposition of a bump function `φ`
is the Fourier multiplier with symbol `φ (2^{-m} ·)`, which is supported in the closed ball of
radius `2^m φ.rOut`.

The symbol of `S_{m+N+1}` equals `1` on the ball of radius `2^{m+N} φ.rIn`. If `φ.rOut ≤ 2^N φ.rIn`,
this ball contains the support of the symbol of `S_{m+1}`, and so `S_{m+1} S_{m+N+1} = S_{m+1}`
(`TemperedDistribution.littlewoodPaleyLowPass_succ_littlewoodPaleyLowPass`).

As `φ` is smooth, this symbol is flat on the boundary sphere, so the part of
`S_{m+1} f` with frequencies close to the sphere is small. Precisely, for `M : ℕ`, `f ∈ Lᵖ` and
`0 < t ≤ 1 / 2`,

`S_{m+1} f = g + h`, with `‖g‖_p ≤ C t ^ M ‖f‖_p` and
`supp 𝓕 h ⊆ {‖ξ‖ ≤ 2^m φ.rOut / (1 + t)}`,

where `C` depends only on `φ` and `M`
(`TemperedDistribution.exists_littlewoodPaleyLowPass_succ_eq_add_and_norm_le`).

This is used for products `S_{m+1} f · v` in which the spectrum of `v` touches the sphere of radius
`2^m φ.rOut`. The low frequencies of such a product only see the part `g`, and hence are small.

For an arbitrary smooth dyadic partition `ψ` (`TauCeti.IsDyadicPartition`), the partial sums
`∑_{k < m} ψₖ(D)` differ from a low-frequency truncation of a bump function by boundedly many
blocks, so they too are bounded on `Lᵖ` uniformly in `m` and `p`
(`TauCeti.IsDyadicPartition.exists_sum_range_fourierMultiplierCLM_eq_and_norm_le`).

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

/-- **The low-pass truncations near the edge of their spectrum.** Let `M` be a natural number.
There is `C ≥ 0`, depending only on `φ` and `M`, with the following property. For `1 ≤ p ≤ ∞`,
`f ∈ Lᵖ`, `m : ℕ` and `0 < t ≤ 1 / 2`, the truncation `S_{m+1} f` is a sum `g + h` of two `Lᵖ`
functions, where `‖g‖_p ≤ C t ^ M ‖f‖_p` and the Fourier transform of `h` vanishes outside the
closed ball of radius `2^m φ.rOut / (1 + t)`, which is smaller than the ball of radius `2^m φ.rOut`
carrying the spectrum of `S_{m+1} f`. -/
theorem exists_littlewoodPaleyLowPass_succ_eq_add_and_norm_le (φ : ContDiffBump (0 : E)) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ) (f : Lp F p (volume : Measure E))
      (t : ℝ), 0 < t → t ≤ 1 / 2 → ∃ g h : Lp F p (volume : Measure E),
        littlewoodPaleyLowPass F φ (m + 1) (f : 𝓢'(E, F)) = ((g + h : Lp F p volume) : 𝓢'(E, F)) ∧
          ‖g‖ ≤ C * t ^ M * ‖f‖ ∧
          IsVanishingOn (𝓕 (h : 𝓢'(E, F)) : 𝓢'(E, F))
            (closedBall 0 (2 ^ m * (φ.rOut / (1 + t))))ᶜ := by
  have hφ : Function.support (φ.lowPassSchwartz one_ne_zero) ⊆ closedBall 0 φ.rOut := by
    simpa using φ.support_lowPassSchwartz_subset one_ne_zero
  obtain ⟨C, s, hC, hsplit⟩ :=
    SchwartzMap.exists_eq_add_integral_norm_fourierInv_le_of_support_subset (V := E) (H := ℂ) M
  refine ⟨C * s.sup (schwartzSeminormFamily ℝ E ℂ) (φ.lowPassSchwartz one_ne_zero),
    by positivity, fun {p} _ m f t ht ht' ↦ ?_⟩
  obtain ⟨σ, τ, hστ, hσ, hτ⟩ := hsplit _ hφ t ht ht'
  have hm : ((2 : ℝ) ^ m)⁻¹ ≠ 0 := by positivity
  -- Rescale the decomposition of the symbol `φ` to the frequency `2^m`.
  obtain ⟨g, hg, hgn⟩ := exists_fourierMultiplierCLM_eq_and_norm_le (σ.dilate hm) f
  obtain ⟨h, hh, -⟩ := exists_fourierMultiplierCLM_eq_and_norm_le (τ.dilate hm) f
  refine ⟨g, h, ?_, ?_, ?_⟩
  · have hsym : (fun ξ ↦ (φ (((2 : ℝ) ^ m)⁻¹ • ξ) : ℂ)) = ⇑(σ.dilate hm) + ⇑(τ.dilate hm) := by
      ext ξ
      have := DFunLike.congr_fun hστ (((2 : ℝ) ^ m)⁻¹ • ξ)
      simpa using this
    rw [littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM, hsym,
      fourierMultiplierCLM_add (σ.dilate hm).hasTemperateGrowth (τ.dilate hm).hasTemperateGrowth,
      add_apply, hg, hh, Lp.toTemperedDistribution_add]
  · rw [SchwartzMap.coe_dilate, TauCeti.integral_norm_fourierInv_comp_smul _ hm] at hgn
    exact hgn.trans (by gcongr)
  · have hτm : Function.support (τ.dilate hm) ⊆ closedBall 0 (2 ^ m * (φ.rOut / (1 + t))) := by
      rw [SchwartzMap.support_dilate, inv_inv]
      refine (Set.smul_set_mono hτ).trans_eq ?_
      rw [smul_closedBall' (by positivity), smul_zero, norm_pow, Real.norm_ofNat]
    rw [← hh]
    refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) _
    exact Function.notMem_support.1 fun h ↦ hξ (hτm h)

/-- **The partial sums of a dyadic partition are bounded on `Lᵖ`**, uniformly in the number of
terms and in `1 ≤ p ≤ ∞`: for `f ∈ Lᵖ`, the low-frequency cut-off `∑_{k < m} ψₖ(D) f` is an `Lᵖ`
function `g` with `‖g‖_p ≤ C ‖f‖_p`. -/
theorem _root_.TauCeti.IsDyadicPartition.exists_sum_range_fourierMultiplierCLM_eq_and_norm_le
    {ψ : ℕ → E → ℝ} (hψ : TauCeti.IsDyadicPartition ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E),
        ∑ k ∈ Finset.range m, fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) (f : 𝓢'(E, F)) = g ∧
          ‖g‖ ≤ C * ‖f‖ := by
  let φ : ContDiffBump (0 : E) := default
  have hφ := φ.isDyadicPartition_inhomogeneousLittlewoodPaley
  obtain ⟨L, hL⟩ := hφ.exists_fourierMultiplierCLM_sum_range_eq (F := F) hψ.toIsDyadicFamily
  obtain ⟨L', hL'⟩ := hψ.exists_fourierMultiplierCLM_sum_range_eq (F := F) hφ.toIsDyadicFamily
  obtain ⟨C, hC⟩ := hψ.toIsDyadicFamily.exists_fourierMultiplierCLM_eq_and_norm_le (F := F)
  set A := ∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖
  refine ⟨(1 + (L + L' + 1 : ℕ) * max C 0) * A, by positivity, fun {p} _ m f ↦ ?_⟩
  -- Cut `f` off with the bump function, at frequencies slightly larger than `2^m`.
  obtain ⟨g, hg, hgn⟩ := exists_littlewoodPaleyLowPass_succ_eq_and_norm_le φ (m + L) f
  rw [littlewoodPaleyLowPass_apply] at hg
  simp only [littlewoodPaleyBlock_apply] at hg
  have hsum : ∑ k ∈ Finset.range m, fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) (f : 𝓢'(E, F)) =
      ∑ k ∈ Finset.range m, fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) (g : 𝓢'(E, F)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [← hg, (hL k _ (by omega) f).1]
  -- The cut-off is the sum of its blocks of index less than `m + L + L' + 1`.
  have hself : ∑ k ∈ Finset.range (m + (L + L' + 1)),
      fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) (g : 𝓢'(E, F)) = g := by
    simp only [← hg, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ (hL' i _ ?_ f).2
    rw [Finset.mem_range] at hi
    omega
  choose h hh hhn using fun k ↦ hC (p := p) k g
  refine ⟨g - ∑ i ∈ Finset.range (L + L' + 1), h (m + i), ?_, ?_⟩
  · rw [Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_sum, hsum, eq_sub_iff_add_eq]
    conv_rhs => rw [← hself, Finset.sum_range_add _ m]
    simp only [hh]
  · calc ‖g - ∑ i ∈ Finset.range (L + L' + 1), h (m + i)‖
        ≤ ‖g‖ + ∑ _i ∈ Finset.range (L + L' + 1), max C 0 * ‖g‖ :=
          (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le_of_le _ fun i _ ↦
            (hhn (m + i)).trans (by gcongr; exact le_max_left _ _)) _)
      _ = (1 + (L + L' + 1 : ℕ) * max C 0) * ‖g‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ (1 + (L + L' + 1 : ℕ) * max C 0) * (A * ‖f‖) := by gcongr
      _ = _ := by ring

end TemperedDistribution
