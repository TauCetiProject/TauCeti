/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Conjugation
public import TauCeti.Analysis.Distribution.TemperedDistribution.RieszDerivBlock

/-!
# Conjugation of the homogeneous Littlewood–Paley blocks

A continuous conjugate-linear map `L : F →L⋆[ℂ] G` acts on `F`-valued tempered distributions by
`(L u) φ = L (u (conj φ))` (`TemperedDistribution.conjPostcompCLM`), which extends `f ↦ L ∘ f` from
functions. This action conjugates and reflects the symbols of Fourier multipliers. The dyadic
cutoffs `ψⱼ` and the Riesz symbols `(2π‖ξ‖)^s` are real and even, so the homogeneous blocks `Pⱼ` and
their Riesz derivatives `|D|^s Pⱼ` commute with `L`, and `L` preserves the space `𝓢'_h` of the
distributions vanishing at low frequencies.

## Main declarations

* `TemperedDistribution.rieszDerivBlock_conjPostcompCLM`: `|D|^s Pⱼ (L u) = L (|D|^s Pⱼ u)`.
* `TemperedDistribution.homogeneousLittlewoodPaleyBlock_conjPostcompCLM`: `Pⱼ (L u) = L (Pⱼ u)`.
* `TemperedDistribution.conjPostcompCLM_mem_vanishingAtLowFrequencies`: if `u ∈ 𝓢'_h`, then
  `L u ∈ 𝓢'_h`.
-/

public section

open scoped SchwartzMap

namespace TemperedDistribution

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] (φ : ContDiffBump (0 : E))

/-- **Riesz derivatives of blocks commute with conjugate-linear maps**, since their symbols
`(2π‖ξ‖)^s ψⱼ ξ` are real and even: `|D|^s Pⱼ (L u) = L (|D|^s Pⱼ u)`. -/
@[simp]
theorem rieszDerivBlock_conjPostcompCLM (L : F →L⋆[ℂ] G) (s : ℝ) (j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock G φ s j (conjPostcompCLM L u) =
      conjPostcompCLM L (rieszDerivBlock F φ s j u) := by
  rw [rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece,
    rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece,
    fourierMultiplierCLM_conjPostcompCLM L (SchwartzMap.hasTemperateGrowth _)]
  congr 3
  funext ξ
  simp [φ.neg]

/-- **The homogeneous blocks commute with conjugate-linear maps**: `Pⱼ (L u) = L (Pⱼ u)`. -/
@[simp]
theorem homogeneousLittlewoodPaleyBlock_conjPostcompCLM (L : F →L⋆[ℂ] G) (j : ℤ) (u : 𝓢'(E, F)) :
    homogeneousLittlewoodPaleyBlock G φ j (conjPostcompCLM L u) =
      conjPostcompCLM L (homogeneousLittlewoodPaleyBlock F φ j u) := by
  simpa only [rieszDerivBlock_zero_left] using rieszDerivBlock_conjPostcompCLM φ L 0 j u

/-- **Conjugate-linear maps preserve `𝓢'_h`.** If `u` vanishes at low frequencies, so does
`L u`. -/
theorem conjPostcompCLM_mem_vanishingAtLowFrequencies (L : F →L⋆[ℂ] G) {u : 𝓢'(E, F)}
    (hu : u ∈ vanishingAtLowFrequencies F φ) :
    conjPostcompCLM L u ∈ vanishingAtLowFrequencies G φ := by
  rw [mem_vanishingAtLowFrequencies_iff_tendsto_sum] at hu ⊢
  refine (((conjPostcompCLM L).continuous.tendsto u).comp hu).congr fun ab ↦ ?_
  rw [Function.comp_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    (homogeneousLittlewoodPaleyBlock_conjPostcompCLM φ L j u).symm

end TemperedDistribution
