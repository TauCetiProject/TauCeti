/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.LinearEquiv
public import TauCeti.Analysis.Distribution.TemperedDistribution.RieszDerivBlock
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Homogeneous blocks under dilations and changes of the bump function

Let `Pⱼ` and `|D|^s Pⱼ`, `j ∈ ℤ`, be the homogeneous Littlewood–Paley blocks built from a bump
function `φ` and their Riesz derivatives, and let `𝓢'_h` be the space of tempered distributions
vanishing at low frequencies, all on a finite-dimensional real inner product space `E`. This file
records how they depend on `φ`, and how they transform under a dilation `x ↦ c x` with `c > 0`.

The dilate `u (c ·)` has Fourier transform supported on `c` times the support of `𝓕 u`. So the
operators built from `φ`, applied to `u (c ·)`, are the dilates of the operators built from
`φ' = φ (c ·)`, applied to `u`: for every `j`,

`Pⱼ (u (c ·)) = (P'ⱼ u) (c ·)` and `|D|^s Pⱼ (u (c ·)) = c^s (|D|^s P'ⱼ u) (c ·)`,

and `u (c ·)` lies in the space `𝓢'_h` of `φ` exactly when `u` lies in that of `φ'`. When `c` is
a power of `2`, the low-pass truncations of `φ'` are those of `φ` with the index shifted, so the
two spaces `𝓢'_h` are equal.

For two arbitrary bump functions we give a sufficient condition: if the low-pass truncations
`Sₐ u` built from `φ` are `Lᵖ` functions tending to `0` in `Lᵖ` as `a → -∞`, for some
`1 ≤ p ≤ ∞`, then `u` lies in the space `𝓢'_h` of every bump function. For `p = ∞` this is the
convergence that Bahouri, Chemin and Danchin ask for in their definition of `𝓢'_h`.

## Main declarations

* `TemperedDistribution.homogeneousLittlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_of_eq_smul`
  and `TemperedDistribution.rieszDerivBlock_compCLMOfContinuousLinearEquiv_of_eq_smul`: the
  blocks of a dilate and their Riesz derivatives.
* `TemperedDistribution.compCLMOfContinuousLinearEquiv_mem_vanishingAtLowFrequencies_iff`:
  dilates of elements of `𝓢'_h`.
* `TemperedDistribution.vanishingAtLowFrequencies_eq_of_two_zpow_smul`: `𝓢'_h` is the same for
  `φ` and `φ (2^k ·)`.
* `TemperedDistribution.mem_vanishingAtLowFrequencies_of_tendsto_Lp`: if the low-pass truncations
  tend to `0` in `Lᵖ`, then `u` lies in `𝓢'_h` for every bump function.
* `TemperedDistribution.homogeneousLittlewoodPaleyBlock_rieszDerivBlock_eq`: for two bump
  functions, `P'ᵢ (|D|^s Pⱼ u) = |D|^s P'ᵢ (Pⱼ u)`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Definition 1.26
  and Chapter 2.
-/

public section

open Filter Topology MeasureTheory
open FourierTransform Distribution
open scoped SchwartzMap ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace TemperedDistribution

variable {φ φ' : ContDiffBump (0 : E)}

/-! ### Dilations -/

section Dilation

variable {e : E ≃L[ℝ] E} {c : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem littlewoodPaley_smul_eq (hφ : ∀ ξ, φ' ξ = φ (c • ξ)) (j : ℤ) (ξ : E) :
    φ.littlewoodPaley j (c • ξ) = φ'.littlewoodPaley j ξ := by
  simp only [ContDiffBump.littlewoodPaley_apply, hφ, smul_comm c]

/-- **The blocks of a dilate.** If `e` is the dilation `x ↦ c x` and `φ' = φ (c ·)`, then the block
`Pⱼ (u (c ·))` built from `φ` is the dilate `(P'ⱼ u) (c ·)` of the block built from `φ'`. -/
theorem homogeneousLittlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_of_eq_smul
    (he : ∀ x, e x = c • x) (hφ : ∀ ξ, φ' ξ = φ (c • ξ)) (j : ℤ) (u : 𝓢'(E, F)) :
    homogeneousLittlewoodPaleyBlock F φ j (compCLMOfContinuousLinearEquiv F e u) =
      compCLMOfContinuousLinearEquiv F e (homogeneousLittlewoodPaleyBlock F φ' j u) := by
  simp only [homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_compCLMOfContinuousLinearEquiv_eq_of_eq_smul he,
    littlewoodPaley_smul_eq hφ]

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
    rw [Pi.smul_apply, φ'.coe_littlewoodPaleyPiece, littlewoodPaley_smul_eq hφ, norm_smul,
      Real.norm_of_nonneg hc.le, mul_left_comm (2 * Real.pi) c,
      Real.mul_rpow hc.le (by positivity), smul_eq_mul]
    simp only [Complex.real_smul]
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

/-- **`𝓢'_h` under dyadic dilations of the bump function.** The bump functions `φ` and
`φ' = φ (2^k ·)`, `k ∈ ℤ`, have the same low-pass truncations up to a shift of the index, so they
define the same space `𝓢'_h`. -/
theorem vanishingAtLowFrequencies_eq_of_two_zpow_smul {k : ℤ}
    (hφ : ∀ ξ, φ' ξ = φ ((2 : ℝ) ^ k • ξ)) :
    vanishingAtLowFrequencies F φ' = vanishingAtLowFrequencies F φ := by
  ext u
  have h (a : ℤ) : (fun ξ ↦ (φ' (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) =
      fun ξ ↦ (φ (((2 : ℝ) ^ (a - k))⁻¹ • ξ) : ℂ) := by
    funext ξ
    rw [hφ, smul_smul, zpow_sub₀ two_ne_zero, inv_div, div_eq_mul_inv]
  simp only [mem_vanishingAtLowFrequencies_iff, h]
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu.comp (tendsto_atBot_add_const_right _ (-k) tendsto_id)⟩
  simpa [Function.comp_def] using hu.comp (tendsto_atBot_add_const_right _ k tendsto_id)

end Dilation

/-! ### Two bump functions -/

/-- **Low-pass truncations tending to `0` in `Lᵖ`.** If the low-pass truncations of `u` built from
`φ` are `Lᵖ` functions `w a`, `1 ≤ p ≤ ∞`, tending to `0` in `Lᵖ` as `a → -∞`, then `u` lies in the
space `𝓢'_h` of every bump function `φ'`. -/
theorem mem_vanishingAtLowFrequencies_of_tendsto_Lp [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : 𝓢'(E, F)} {w : ℤ → Lp F p (volume : Measure E)}
    (hw : ∀ a : ℤ, fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) u = w a)
    (hlim : Tendsto w atBot (𝓝 0)) (φ' : ContDiffBump (0 : E)) :
    u ∈ vanishingAtLowFrequencies F φ' := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (φ'.rOut / φ.rIn) (one_lt_two (α := ℝ))
  -- The truncation built from `φ'` at frequency `2^a` factors through the one of `φ` at `2^(a+L)`.
  have hfac (a : ℤ) : fourierMultiplierCLM F (fun ξ ↦ (φ' (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) u =
      fourierMultiplierCLM F (fun ξ ↦ (φ' (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ))
        (w (a + L) : 𝓢'(E, F)) := by
    rw [← hw, ← φ'.coe_lowPassSchwartz (zpow_ne_zero a two_ne_zero),
      ← φ.coe_lowPassSchwartz (zpow_ne_zero (a + L) two_ne_zero),
      fourierMultiplierCLM_fourierMultiplierCLM_apply (SchwartzMap.hasTemperateGrowth _)
        (SchwartzMap.hasTemperateGrowth _)]
    congr 2
    funext ξ
    rw [Pi.mul_apply, φ'.coe_lowPassSchwartz, φ.coe_lowPassSchwartz]
    by_cases hξ : φ' (((2 : ℝ) ^ a)⁻¹ • ξ) = 0
    · simp [hξ]
    have hlt : ‖((2 : ℝ) ^ a)⁻¹ • ξ‖ < φ'.rOut := by
      by_contra h
      exact hξ (φ'.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.1 h))
    have hone : φ (((2 : ℝ) ^ (a + L))⁻¹ • ξ) = 1 := by
      refine φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
      rw [zpow_add₀ two_ne_zero, mul_inv, mul_comm, ← smul_smul, norm_smul, zpow_natCast,
        Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
      exact hlt.le.trans ((div_lt_iff₀ φ.rIn_pos).1 hL).le
    simp [hone]
  choose g hg hgw using fun a : ℤ ↦ exists_fourierMultiplierCLM_inv_smul_eq_and_norm_le φ'
    (zpow_ne_zero a (two_ne_zero (α := ℝ))) (w (a + L))
  have hg0 : Tendsto g atBot (𝓝 0) := by
    refine squeeze_zero_norm hgw ?_
    simpa using ((hlim.comp (tendsto_atBot_add_const_right _ (L : ℤ) tendsto_id)).norm).const_mul
      (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ' ξ : ℂ)) x‖)
  rw [mem_vanishingAtLowFrequencies_iff]
  simp only [hfac, hg]
  simpa [Function.comp_def] using
    ((Lp.toTemperedDistributionCLM F (volume : Measure E) p).continuous.tendsto 0).comp hg0

/-- **Riesz derivatives and blocks of two bump functions.** The Riesz derivative can be moved from
the block `Pⱼ` of `φ` to the block `P'ᵢ` of `φ'`: `P'ᵢ (|D|^s Pⱼ u) = |D|^s P'ᵢ (Pⱼ u)`. -/
theorem homogeneousLittlewoodPaleyBlock_rieszDerivBlock_eq (φ φ' : ContDiffBump (0 : E)) (s : ℝ)
    (i j : ℤ) (u : 𝓢'(E, F)) :
    homogeneousLittlewoodPaleyBlock F φ' i (rieszDerivBlock F φ s j u) =
      rieszDerivBlock F φ' s i (homogeneousLittlewoodPaleyBlock F φ j u) := by
  simp only [rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece,
    homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (SchwartzMap.hasTemperateGrowth _)
      (φ'.hasTemperateGrowth_ofReal_littlewoodPaley i),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
      (SchwartzMap.hasTemperateGrowth _)]
  congr 2
  funext ξ
  simp only [Pi.mul_apply, ContDiffBump.coe_littlewoodPaleyPiece, Complex.real_smul]
  ring

end TemperedDistribution
