/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.HomogeneousDyadicPartition
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Distribution.SchwartzSpace.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Frequency blocks of a smooth homogeneous dyadic partition

Let `ψⱼ`, `j ∈ ℤ`, be a smooth homogeneous dyadic partition
(`TauCeti.IsHomogeneousDyadicPartition`) of a finite-dimensional real inner product space, or more
generally a smooth homogeneous dyadic family (`TauCeti.IsHomogeneousDyadicFamily`), whose pieces
need not sum to `1`. The Fourier multipliers `ψⱼ(D) = 𝓕⁻ ψⱼ 𝓕` cut a tempered distribution into
frequency blocks. This file proves the two facts on which their use in homogeneous function spaces
rests.

* The blocks of a homogeneous dyadic family are bounded on `Lᵖ`, uniformly in `j ∈ ℤ` and
  `1 ≤ p ≤ ∞`, because the convolution kernels `𝓕⁻ ψⱼ` have uniformly bounded `L¹` norms: the
  dilates `ψⱼ (2^j ·)` are supported in one ball and have derivatives bounded uniformly in `j`, and
  dilation does not change the `L¹` norm of the kernel.
* The blocks of a homogeneous dyadic partition `ψ` determine those of a homogeneous dyadic family
  `ψ'` through nearby indices: `ψ'ⱼ(D) u = ∑_{j - L ≤ k < j + L} ψ'ⱼ(D) ψₖ(D) u` for every tempered
  distribution `u`. The identity is exact, not only modulo distributions with spectrum at the
  origin, because `ψ'ⱼ` vanishes near the origin.

The homogeneous Littlewood–Paley blocks of a bump function
(`TemperedDistribution.homogeneousLittlewoodPaleyBlock`) are the case of
`ContDiffBump.isHomogeneousDyadicPartition_littlewoodPaley`.

## Main declarations

* `TauCeti.IsHomogeneousDyadicFamily.hasTemperateGrowth_ofReal`: the pieces are Fourier multipliers.
* `TauCeti.IsHomogeneousDyadicFamily.exists_integral_norm_fourierInv_le`: the `L¹` kernel bound.
* `TauCeti.IsHomogeneousDyadicFamily.exists_fourierMultiplierCLM_eq_and_norm_le`: the `Lᵖ` bound.
* `TauCeti.IsHomogeneousDyadicPartition.exists_fourierMultiplierCLM_eq_sum_Ico`: the blocks of a
  homogeneous dyadic family as finite sums over the blocks of a homogeneous dyadic partition.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Sections 2.2
  and 2.3.
-/

public section

open FourierTransform MeasureTheory Module TemperedDistribution
open scoped ContDiff ENNReal SchwartzMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E]

namespace IsHomogeneousDyadicFamily

/-- The pieces of a homogeneous dyadic family, as complex-valued functions, have temperate growth,
so they are Fourier multipliers. -/
theorem hasTemperateGrowth_ofReal [NormedSpace ℝ E] {ψ : ℤ → E → ℝ}
    (hψ : IsHomogeneousDyadicFamily ψ) (j : ℤ) : (fun ξ ↦ (ψ j ξ : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp <| .of_norm_iteratedFDeriv_le (hψ.contDiff j) fun k ↦
    have ⟨B, hB⟩ := hψ.exists_norm_iteratedFDeriv_le k
    ⟨B / (2 ^ j) ^ k, hB j⟩

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ψ : ℤ → E → ℝ}

/-- **The kernels of a homogeneous dyadic family are bounded in `L¹`:** `∫ ‖𝓕⁻ ψⱼ x‖ dx ≤ C` with
`C` independent of `j ∈ ℤ`. -/
theorem exists_integral_norm_fourierInv_le (hψ : IsHomogeneousDyadicFamily ψ) :
    ∃ C : ℝ, ∀ j : ℤ, ∫ x, ‖𝓕⁻ (fun ξ ↦ (ψ j ξ : ℂ)) x‖ ≤ C := by
  choose B hB using hψ.exists_norm_iteratedFDeriv_le
  obtain ⟨a, b, -, hab⟩ := hψ.exists_norm_le_and_le_norm
  obtain ⟨C, hC⟩ := exists_integral_norm_fourierInv_cutoff_smul_le (E := E) (H := ℂ) 0
    (N := finrank ℝ E + 1) (by omega) (b := 1 + b ^ 2) one_pos B
  refine ⟨C, fun j ↦ ?_⟩
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  -- The dilate `ψⱼ (2^j ·)` lives at scale `1`, and its kernel has the same `L¹` norm.
  rw [← integral_norm_fourierInv_comp_smul (fun ξ ↦ (ψ j ξ : ℂ)) h2.ne']
  have hsupp : tsupport (fun ξ ↦ ψ j ((2 : ℝ) ^ j • ξ)) ⊆ Metric.closedBall 0 b := by
    refine closure_minimal (fun ξ hξ ↦ mem_closedBall_zero_iff.2 ?_) Metric.isClosed_closedBall
    have h := (hab j _ hξ).1
    rw [norm_smul, Real.norm_of_nonneg h2.le] at h
    exact le_of_mul_le_mul_left h h2
  have h1 (i : ℕ) (ξ : E) :
      ‖iteratedFDeriv ℝ i (fun _ : E ↦ (1 : ℂ)) ξ‖ ≤ 1 * (1 + ‖ξ‖ ^ 2) ^ (((0 : ℝ) - i) / 2) := by
    rcases i with _ | i
    · simp
    · rw [iteratedFDeriv_succ_const]
      simpa using by positivity
  simpa using hC (fun _ ↦ 1) 1 contDiff_const (fun i _ ↦ h1 i) 1 (fun ξ ↦ ψ j ((2 : ℝ) ^ j • ξ))
    one_pos ((hψ.contDiff j).comp (contDiff_const_smul _))
    (fun ξ hξ ↦ by
      have := mem_closedBall_zero_iff.1 (hsupp hξ)
      constructor <;> nlinarith [norm_nonneg ξ])
    fun k _ ξ ↦ by
      rw [norm_iteratedFDeriv_comp_const_smul, norm_zpow, Real.norm_two, one_pow, div_one,
        ← le_div_iff₀' (by positivity)]
      exact hB k j _

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The blocks of a homogeneous dyadic family are bounded on `Lᵖ`**, uniformly in `j ∈ ℤ` and
`1 ≤ p ≤ ∞`: for `f ∈ Lᵖ` the block `ψⱼ(D) f` is an `Lᵖ` function `g` with `‖g‖_p ≤ C ‖f‖_p`. -/
theorem exists_fourierMultiplierCLM_eq_and_norm_le [CompleteSpace F]
    (hψ : IsHomogeneousDyadicFamily ψ) :
    ∃ C : ℝ, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E),
        fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := hψ.exists_integral_norm_fourierInv_le
  refine ⟨C, fun {p} _ j f ↦ ?_⟩
  -- The multiplier `ψⱼ` is a Schwartz function.
  set σ : 𝓢(E, ℂ) := ((hψ.hasCompactSupport j).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hψ.contDiff j))
  have hσ : ⇑σ = fun ξ ↦ (ψ j ξ : ℂ) := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  obtain ⟨g, hg, hgf⟩ := TemperedDistribution.exists_fourierMultiplierCLM_eq_and_norm_le σ f
  rw [hσ] at hg hgf
  exact ⟨g, hg, hgf.trans (mul_le_mul_of_nonneg_right (hC j) (norm_nonneg f))⟩

end IsHomogeneousDyadicFamily

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {ψ ψ' : ℤ → E → ℝ}

/-- **The blocks of a homogeneous dyadic partition and of a homogeneous dyadic family interact only
at nearby indices:** there is `L` with `ψ'ⱼ(D) u = ∑_{j - L ≤ k < j + L} ψ'ⱼ(D) ψₖ(D) u` for every
`j ∈ ℤ` and every tempered distribution `u`. -/
theorem IsHomogeneousDyadicPartition.exists_fourierMultiplierCLM_eq_sum_Ico
    (hψ : IsHomogeneousDyadicPartition ψ) (hψ' : IsHomogeneousDyadicFamily ψ') :
    ∃ L : ℕ, ∀ (j : ℤ) (u : 𝓢'(E, F)), fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ)) u =
      ∑ k ∈ Finset.Ico (j - L) (j + L), fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ))
        (fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u) := by
  obtain ⟨L, hL⟩ := hψ'.exists_eq_sum_Ico_mul hψ
  refine ⟨L, fun j u ↦ ?_⟩
  have hsymb : (fun ξ ↦ (ψ' j ξ : ℂ)) = fun ξ ↦ ∑ k ∈ Finset.Ico (j - L) (j + L),
      ((fun ξ ↦ (ψ k ξ : ℂ)) * fun ξ ↦ (ψ' j ξ : ℂ)) ξ := by
    funext ξ
    conv_lhs => rw [hL j ξ]
    simp [mul_comm]
  conv_lhs => rw [hsymb, fourierMultiplierCLM_sum F fun k _ ↦
    (hψ.hasTemperateGrowth_ofReal k).mul (hψ'.hasTemperateGrowth_ofReal j)]
  rw [sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ (fourierMultiplierCLM_fourierMultiplierCLM_apply
    (hψ.hasTemperateGrowth_ofReal k) (hψ'.hasTemperateGrowth_ofReal j) u).symm

end TauCeti
