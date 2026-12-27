/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Complexification
public import TauCeti.Analysis.Fourier.Multiplier.Norm
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp.Tensor
import TauCeti.Analysis.Fourier.Multiplier.OperatorNorm

/-!
# Norms of real Fourier multipliers identified on Schwartz tensors

For a conjugate-symmetric scalar symbol with a bounded Gaussian realization, its action
on real scalar Schwartz functions tensored with individual vectors determines the real
operator and its norm. No finite-dimensionality assumption on the Banach fibre is needed.
These tests allow real Hilbert and Riesz realizations to be compared through their symbols.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 2.1 and 5.5.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform SchwartzMap

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)] {m : V → ℂ}

namespace ContinuousLinearMap

open TauCeti

/-- A real operator identified on scalar real Schwartz tensors has the norm of the bounded
Gaussian realization of its conjugate-symmetric symbol. Tensor tests suffice even on an
infinite-dimensional Banach fibre. -/
theorem norm_eq_of_real_schwartz_smul
    (T : Lp (GaussianComplexification p X) p (volume : Measure V) →L[ℂ]
      Lp (GaussianComplexification p X) p (volume : Measure V))
    (A : Lp X p (volume : Measure V) →L[ℝ] Lp X p (volume : Measure V))
    (hT : ∀ (b : V → GaussianComplexification p X) (_hb : Integrable b)
      (hbp : MemLp (𝓕⁻ b) p volume),
      (T (hbp.toLp (𝓕⁻ b)) : V → GaussianComplexification p X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ m ξ • b ξ))
    (hs : ∀ᵐ ξ ∂volume, m (-ξ) = star (m ξ))
    (hA : ∀ (φ : 𝓢(V, ℝ)) (u : X),
      (A ((φ.postcompCLM (toSpanSingleton ℝ u)).toLp p volume) : V → X) =ᵐ[volume]
        fun x ↦ (𝓕⁻ (fun ξ ↦ m ξ * 𝓕 (fun y : V ↦ (φ y : ℂ)) ξ) x).re • u) :
    ‖T‖ = ‖A‖ := by
  obtain ⟨B, ⟨hB, hn⟩, -⟩ := T.existsUnique_real_restriction_of_fourier hT hs
  have heq : A = B := by
    apply ext_schwartzMap_smul_toLp (Fact.out : p ≠ ∞)
    intro φ u
    exact Lp.ext ((hA φ u).trans
      (B.apply_real_schwartz_smul_of_fourier T hT (fun f ↦ (hB f).symm) φ u).symm)
  rw [heq]
  exact hn.symm

/-- For a conjugate-symmetric symbol with finite Gaussian multiplier norm, every bounded real
operator with its scalar Schwartz tensor formula has exactly that extended norm. -/
theorem enorm_eq_fourierMultiplierNorm_of_real_schwartz_smul
    (A : Lp X p (volume : Measure V) →L[ℝ] Lp X p (volume : Measure V))
    (hm : fourierMultiplierNorm p
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (GaussianComplexification p X)) ≠ ∞)
    (hs : ∀ᵐ ξ ∂volume, m (-ξ) = star (m ξ))
    (hA : ∀ (φ : 𝓢(V, ℝ)) (u : X),
      (A ((φ.postcompCLM (toSpanSingleton ℝ u)).toLp p volume) : V → X) =ᵐ[volume]
        fun x ↦ (𝓕⁻ (fun ξ ↦ m ξ * 𝓕 (fun y : V ↦ (φ y : ℂ)) ξ) x).re • u) :
    ‖A‖ₑ = fourierMultiplierNorm p
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (GaussianComplexification p X)) := by
  obtain ⟨C, hC⟩ := fourierMultiplierNorm_ne_top_iff.mp hm
  obtain ⟨T, -, hT, -⟩ := exists_fourierMultiplier_extension (Fact.out : p ≠ ∞)
    (fun _ hb _ ↦ hC.isFourierSymbol.integrable_apply hb)
    (fun _ hb hbp ↦ (hC.memLp_and_eLpNorm_le hb hbp).2)
  have hn := T.norm_eq_of_real_schwartz_smul A (by
    simpa only [smul_apply, id_apply] using hT) hs hA
  rw [← eNorm_eq_iff_norm_eq.mpr hn]
  exact T.opENorm_eq_fourierMultiplierNorm (Fact.out : p ≠ ∞) hC.isFourierSymbol hT

end ContinuousLinearMap

namespace TauCeti

/-- A conjugate-symmetric symbol with finite Gaussian multiplier norm admits a unique bounded
real operator satisfying the multiplier formula on scalar Schwartz tensors. -/
theorem existsUnique_real_schwartz_smul_of_fourierMultiplierNorm_ne_top
    (hm : fourierMultiplierNorm p
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (GaussianComplexification p X)) ≠ ∞)
    (hs : ∀ᵐ ξ ∂volume, m (-ξ) = star (m ξ)) :
    ∃! A : Lp X p (volume : Measure V) →L[ℝ] Lp X p (volume : Measure V),
      ∀ (φ : 𝓢(V, ℝ)) (u : X),
        (A ((φ.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ u)).toLp p volume) : V → X)
          =ᵐ[volume] fun x ↦ (𝓕⁻ (fun ξ ↦ m ξ * 𝓕 (fun y : V ↦ (φ y : ℂ)) ξ) x).re • u := by
  obtain ⟨T, A, -, -, hT, hA⟩ :=
    (fourierMultiplierBound_norm_toNNReal hm).exists_extension_and_real_restriction hs
  have ht := A.apply_real_schwartz_smul_of_fourier T hT (fun f ↦ (hA f).symm)
  refine ⟨A, ht, ?_⟩
  intro B hB
  apply ContinuousLinearMap.ext_schwartzMap_smul_toLp (Fact.out : p ≠ ∞)
  intro φ u
  exact Lp.ext ((hB φ u).trans (ht φ u).symm)

end TauCeti
