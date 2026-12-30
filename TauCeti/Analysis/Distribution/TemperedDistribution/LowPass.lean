/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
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

The corresponding decomposition of the symbol is
`SchwartzMap.exists_eq_add_seminorm_le_of_support_subset`, whose remainder is an iterated
difference of dilates. The `L¹` norm of the kernel of a symbol is bounded by finitely many Schwartz
seminorms of the symbol, and does not change under dilation.
-/

public section

noncomputable section

open MeasureTheory Metric Distribution FourierTransform
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Shrinking the support of a symbol up to a kernel of small `L¹` norm.** Let `σ` be a Schwartz
function supported in the closed ball of radius `R`, and let `M` be a natural number. For
`0 < t ≤ 1 / 2` there is a decomposition `σ = g + h` in which `h` is supported in the ball of radius
`R / (1 + t)` and the kernel `𝓕⁻ g` has `L¹` norm at most `C t ^ M`, with `C` independent of `t`. -/
theorem SchwartzMap.exists_eq_add_integral_norm_fourierInv_le_of_support_subset (σ : 𝓢(E, ℂ))
    {R : ℝ} (hσ : Function.support σ ⊆ closedBall 0 R) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ g h : 𝓢(E, ℂ), σ = g + h ∧
      ∫ x, ‖𝓕⁻ (g : E → ℂ) x‖ ≤ C * t ^ M ∧ Function.support h ⊆ closedBall 0 (R / (1 + t)) := by
  -- The `L¹` norm of the kernel is a continuous seminorm on Schwartz space.
  let q : Seminorm ℝ 𝓢(E, ℂ) := (normSeminorm ℝ (Lp ℂ 1 (volume : Measure E))).comp
    ((toLpCLM ℝ ℂ 1 volume).comp (fourierInvCLM ℝ 𝓢(E, ℂ))).toLinearMap
  have hq : Continuous q :=
    continuous_norm.comp ((toLpCLM ℝ ℂ 1 volume).comp (fourierInvCLM ℝ 𝓢(E, ℂ))).continuous
  have hqv (g : 𝓢(E, ℂ)) : q g = ∫ x, ‖𝓕⁻ (g : E → ℂ) x‖ := by
    change ‖(𝓕⁻ g).toLp 1 volume‖ = _
    rw [L1.norm_eq_integral_norm, ← SchwartzMap.fourierInv_coe]
    refine integral_congr_ae ?_
    filter_upwards [(𝓕⁻ g).coeFn_toLp one_ne_zero] with x hx
    rw [hx]
  obtain ⟨s, K, -, hK⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ E ℂ) q hq
  obtain ⟨C, hC, h⟩ := σ.exists_eq_add_seminorm_le_of_support_subset hσ M
  refine ⟨K * ∑ i ∈ s, C i.1 i.2, mul_nonneg K.coe_nonneg (Finset.sum_nonneg fun i _ ↦ hC _ _),
    fun t ht ht' ↦ ?_⟩
  obtain ⟨g, h, hgh, hg, hh⟩ := h t ht ht'
  refine ⟨g, h, hgh, ?_, hh⟩
  rw [← hqv, mul_assoc]
  refine (hK g).trans ?_
  rw [_root_.smul_apply, NNReal.smul_def, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le
    (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hC _ _) (by positivity)) fun i hi ↦ ?_) K.coe_nonneg
  exact (hg i.1 i.2).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun i ↦ C i.1 i.2) (fun i _ ↦ hC _ _) hi) (by positivity))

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
    (φ.lowPassSchwartz hm).hasTemperateGrowth (fun ξ hξ ↦ ?_) u
  rw [Function.mem_support, φ.lowPassSchwartz_apply, Complex.ofReal_ne_zero,
    ← Function.mem_support, φ.support_eq, mem_ball_zero_iff, norm_smul, norm_inv, norm_pow,
    Real.norm_ofNat, inv_mul_lt_iff₀ (by positivity)] at hξ
  rw [mem_closedBall_zero_iff, pow_add, mul_assoc]
  exact hξ.le.trans (by gcongr)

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
    intro ξ hξ
    rw [Function.mem_support, φ.lowPassSchwartz_apply, inv_one, one_smul,
      Complex.ofReal_ne_zero, ← Function.mem_support, φ.support_eq] at hξ
    exact ball_subset_closedBall hξ
  obtain ⟨C, hC, hsplit⟩ :=
    (φ.lowPassSchwartz one_ne_zero).exists_eq_add_integral_norm_fourierInv_le_of_support_subset hφ M
  refine ⟨C, hC, fun {p} _ m f t ht ht' ↦ ?_⟩
  obtain ⟨σ, τ, hστ, hσ, hτ⟩ := hsplit t ht ht'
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
  · rw [← hh]
    refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) _
    by_contra hne
    rw [SchwartzMap.dilate_apply] at hne
    have := mem_closedBall_zero_iff.1 (hτ hne)
    rw [norm_smul, norm_inv, norm_pow, Real.norm_ofNat, inv_mul_le_iff₀ (by positivity)] at this
    exact hξ (mem_closedBall_zero_iff.2 this)

end TemperedDistribution
