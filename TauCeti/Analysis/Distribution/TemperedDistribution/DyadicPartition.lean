/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.DyadicPartition
import TauCeti.Analysis.Distribution.SchwartzSpace.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# Frequency blocks of a smooth dyadic partition

Let `ψ₀, ψ₁, ψ₂, …` be a smooth inhomogeneous dyadic partition (`TauCeti.IsDyadicPartition`) of a
finite-dimensional real inner product space. The Fourier multipliers `ψⱼ(D) = 𝓕⁻ ψⱼ 𝓕` cut a
tempered distribution into frequency blocks. This file proves the two facts on which their use in
function spaces rests, for every such partition and every `1 ≤ p ≤ ∞`.

* The blocks are bounded on `Lᵖ`, uniformly in `j` and `p`, because the convolution kernels `𝓕⁻ ψⱼ`
  have uniformly bounded `L¹` norms.
* The blocks of two partitions control each other: `ψ'ⱼ(D) u = ∑ₖ ψ'ⱼ(D) ψₖ(D) u`, where only the
  indices `j - L ≤ k < j + L` contribute, so that `2^{js} ‖ψ'ⱼ(D) u‖_p` is at most a constant times
  `∑_{j - L ≤ k < j + L} 2^{ks} ‖ψₖ(D) u‖_p`.

The Littlewood–Paley blocks of a bump function (`TemperedDistribution.littlewoodPaleyBlock`) are the
case of `ContDiffBump.isDyadicPartition_inhomogeneousLittlewoodPaley`.

## Main declarations

* `TauCeti.IsDyadicPartition.hasTemperateGrowth_ofReal`: the pieces are Fourier multipliers.
* `TauCeti.IsDyadicPartition.exists_integral_norm_fourierInv_le`: the uniform `L¹` kernel bound.
* `TauCeti.IsDyadicPartition.exists_fourierMultiplierCLM_eq_and_norm_le`: the uniform `Lᵖ` bound.
* `TauCeti.IsDyadicPartition.exists_fourierMultiplierCLM_eq_sum_Ico`: the blocks of one partition as
  finite sums over the blocks of another.
* `TauCeti.IsDyadicPartition.exists_fourierMultiplierCLM_eq_and_two_rpow_mul_norm_le`: the weighted
  comparison of the blocks of two partitions.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
* H. Triebel, *Theory of Function Spaces*, Section 2.3.2.
-/

public section

open FourierTransform MeasureTheory Module TemperedDistribution
open scoped ContDiff ENNReal SchwartzMap

namespace TauCeti.IsDyadicPartition

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ψ ψ' : ℕ → E → ℝ}

/-- Each piece of a dyadic partition is a Schwartz function. -/
private theorem exists_schwartzMap_coe_eq (hψ : IsDyadicPartition ψ) (j : ℕ) :
    ∃ σ : 𝓢(E, ℂ), ⇑σ = fun ξ ↦ (ψ j ξ : ℂ) :=
  ⟨((hψ.hasCompactSupport j).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hψ.contDiff j)),
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)⟩

/-- The pieces of a dyadic partition have temperate growth, so they are Fourier multipliers. -/
theorem hasTemperateGrowth_ofReal (hψ : IsDyadicPartition ψ) (j : ℕ) :
    (fun ξ ↦ (ψ j ξ : ℂ)).HasTemperateGrowth := by
  obtain ⟨σ, hσ⟩ := hψ.exists_schwartzMap_coe_eq j
  exact hσ ▸ σ.hasTemperateGrowth

variable [MeasurableSpace E] [BorelSpace E]

/-- **The kernels of a dyadic partition are bounded in `L¹`:** `∫ ‖𝓕⁻ ψⱼ x‖ dx ≤ C` with `C`
independent of `j`. -/
theorem exists_integral_norm_fourierInv_le (hψ : IsDyadicPartition ψ) :
    ∃ C : ℝ, ∀ j : ℕ, ∫ x, ‖𝓕⁻ (fun ξ ↦ (ψ j ξ : ℂ)) x‖ ≤ C := by
  choose B hB using hψ.exists_norm_iteratedFDeriv_le
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_le_one_add_norm_sq_and_one_add_norm_sq_le_of_mem_tsupport
  obtain ⟨C, hC⟩ := exists_integral_norm_fourierInv_cutoff_smul_le (E := E) (H := ℂ) 0
    (N := finrank ℝ E + 1) (by omega) (b := b) ha B
  refine ⟨C, fun j ↦ ?_⟩
  -- The constant function `1` is a symbol of order `0`.
  have h1 (i : ℕ) (ξ : E) :
      ‖iteratedFDeriv ℝ i (fun _ : E ↦ (1 : ℂ)) ξ‖ ≤ 1 * (1 + ‖ξ‖ ^ 2) ^ (((0 : ℝ) - i) / 2) := by
    rcases i with _ | i
    · simp
    · rw [iteratedFDeriv_succ_const]
      simpa using by positivity
  simpa using hC (fun _ ↦ 1) 1 contDiff_const (fun i _ ↦ h1 i) (2 ^ j) (ψ j) (by positivity)
    (hψ.contDiff j) (hab j) fun k _ ↦ hB k j

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The blocks of a dyadic partition are bounded on `Lᵖ`**, uniformly in `j` and `1 ≤ p ≤ ∞`:
for `f ∈ Lᵖ` the block `ψⱼ(D) f` is an `Lᵖ` function `g` with `‖g‖_p ≤ C ‖f‖_p`. -/
theorem exists_fourierMultiplierCLM_eq_and_norm_le [CompleteSpace F] (hψ : IsDyadicPartition ψ) :
    ∃ C : ℝ, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E),
        fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := hψ.exists_integral_norm_fourierInv_le
  refine ⟨C, fun {p} _ j f ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hψ.exists_schwartzMap_coe_eq j
  obtain ⟨g, hg, hgf⟩ := TemperedDistribution.exists_fourierMultiplierCLM_eq_and_norm_le σ f
  rw [hσ] at hg hgf
  exact ⟨g, hg, hgf.trans (mul_le_mul_of_nonneg_right (hC j) (norm_nonneg f))⟩

/-- **The blocks of two dyadic partitions interact only at nearby indices:** there is `L` with
`ψ'ⱼ(D) u = ∑_{j - L ≤ k < j + L} ψ'ⱼ(D) ψₖ(D) u` for every `j` and every tempered distribution
`u`. -/
theorem exists_fourierMultiplierCLM_eq_sum_Ico (hψ : IsDyadicPartition ψ)
    (hψ' : IsDyadicPartition ψ') :
    ∃ L : ℕ, ∀ (j : ℕ) (u : 𝓢'(E, F)), fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ)) u =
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

/-- **The blocks of one dyadic partition control those of another.** If the blocks `ψₖ(D) u` of a
tempered distribution are `Lᵖ` functions `fₖ`, then the blocks `ψ'ⱼ(D) u` for another dyadic
partition are `Lᵖ` functions `f'ⱼ`, with
`2^{js} ‖f'ⱼ‖_p ≤ K ∑_{j - L ≤ k < j + L} 2^{ks} ‖fₖ‖_p`. The constants `K` and `L` do not depend
on `p` or `u`. -/
theorem exists_fourierMultiplierCLM_eq_and_two_rpow_mul_norm_le [CompleteSpace F]
    (hψ : IsDyadicPartition ψ) (hψ' : IsDyadicPartition ψ') (s : ℝ) :
    ∃ K : ℝ, ∃ L : ℕ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)}
      (f : ℕ → Lp F p (volume : Measure E)),
      (∀ k, fourierMultiplierCLM F (fun ξ ↦ (ψ k ξ : ℂ)) u = f k) →
      ∃ f' : ℕ → Lp F p (volume : Measure E),
        (∀ j, fourierMultiplierCLM F (fun ξ ↦ (ψ' j ξ : ℂ)) u = f' j) ∧
        ∀ j : ℕ, 2 ^ (s * j) * ‖f' j‖ ≤
          K * ∑ k ∈ Finset.Ico (j - L) (j + L), 2 ^ (s * k) * ‖f k‖ := by
  obtain ⟨L, hL⟩ := hψ.exists_fourierMultiplierCLM_eq_sum_Ico (F := F) hψ'
  obtain ⟨C, hC⟩ := hψ'.exists_fourierMultiplierCLM_eq_and_norm_le (F := F)
  refine ⟨max C 0 * 2 ^ (|s| * L), L, by positivity, fun {p} _ {u} f hf ↦ ?_⟩
  choose g hg hgC using fun j k ↦ hC (p := p) j (f k)
  refine ⟨fun j ↦ ∑ k ∈ Finset.Ico (j - L) (j + L), g j k, fun j ↦ ?_, fun j ↦
    two_rpow_mul_norm_sum_Ico_le s (hgC j) j L⟩
  rw [hL j u, Lp.toTemperedDistribution_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hf k, hg j k]

end TauCeti.IsDyadicPartition
