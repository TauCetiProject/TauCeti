/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Lp
public import TauCeti.Analysis.Fourier.Multiplier.RealSchwartz.Tensor
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp.Tensor

/-!
# Identifying real Riesz transforms by scalar Schwartz tensors

Suppose the Hilbert symbol is a bounded multiplier on the Gaussian complexification of a
real Banach space. Every bounded real Hilbert realization and every bounded real regularized
Riesz realization specified on scalar Schwartz tensors have the same operator norm in each
unit direction. The real Riesz realization exists and is unique under these tests.

The statements do not require a prescribed complex companion or an intertwining identity for
the real operators. They include zero regularization and every finite exponent at least one.
Boundedness of the Gaussian Hilbert multiplier remains an explicit hypothesis.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.5.
-/

public noncomputable section

open MeasureTheory TauCeti
open scoped ENNReal NNReal FourierTransform SchwartzMap

namespace ContinuousLinearMap

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]

/-- Real Hilbert and regularized Riesz realizations identified only on scalar Schwartz
tensors have the same norm in every unit direction, provided the Gaussian Hilbert
multiplier is bounded. -/
theorem norm_eq_hilbert_of_real_regularizedRiesz
    (R : Lp X p (volume : Measure V) →L[ℝ] Lp X p (volume : Measure V))
    (H : Lp X p (volume : Measure ℝ) →L[ℝ] Lp X p (volume : Measure ℝ))
    (hm : fourierMultiplierNorm p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ •
        ContinuousLinearMap.id ℂ (GaussianComplexification p X)) ≠ ∞)
    (a : ℝ≥0) {v : V} (hv : ‖v‖ = 1)
    (hR : ∀ (φ : 𝓢(V, ℝ)) (u : X),
      (R ((φ.postcompCLM (toSpanSingleton ℝ u)).toLp p volume) : V → X) =ᵐ[volume]
        fun x ↦ (𝓕⁻ (fun ξ ↦ a.regularizedRieszSymbol v ξ *
          𝓕 (fun y : V ↦ (φ y : ℂ)) ξ) x).re • u)
    (hH : ∀ (φ : 𝓢(ℝ, ℝ)) (u : X),
      (H ((φ.postcompCLM (toSpanSingleton ℝ u)).toLp p volume) : ℝ → X) =ᵐ[volume]
        fun x ↦ (𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ *
          𝓕 (fun y : ℝ ↦ (φ y : ℂ)) ξ) x).re • u) :
    ‖R‖ = ‖H‖ := by
  have hn := fourierMultiplierNorm_regularizedRiesz_eq_hilbert
    (X := GaussianComplexification p X) (Fact.out : 1 ≤ p) a hv
  have hRn := R.enorm_eq_fourierMultiplierNorm_of_real_schwartz_smul
    (hn ▸ hm) (.of_forall fun ξ ↦ by simp) hR
  have hHn := H.enorm_eq_fourierMultiplierNorm_of_real_schwartz_smul hm
    (.of_forall fun ξ ↦ by simp [rieszSymbol_neg_right]) hH
  have heq : ‖R‖ₑ = ‖H‖ₑ := hRn.trans (hn.trans hHn.symm)
  simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using
    congrArg ENNReal.toReal heq

/-- A real Hilbert realization and a bounded Gaussian Hilbert symbol give a unique real
regularized Riesz realization specified by scalar Schwartz tensors. Its norm is exactly
the Hilbert norm, independently of dimension and nonnegative regularization. -/
theorem existsUnique_real_regularizedRiesz_of_hilbert
    (H : Lp X p (volume : Measure ℝ) →L[ℝ] Lp X p (volume : Measure ℝ))
    (hm : fourierMultiplierNorm p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ •
        ContinuousLinearMap.id ℂ (GaussianComplexification p X)) ≠ ∞)
    (hH : ∀ (φ : 𝓢(ℝ, ℝ)) (u : X),
      (H ((φ.postcompCLM (toSpanSingleton ℝ u)).toLp p volume) : ℝ → X) =ᵐ[volume]
        fun x ↦ (𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ *
          𝓕 (fun y : ℝ ↦ (φ y : ℂ)) ξ) x).re • u)
    (a : ℝ≥0) {v : V} (hv : ‖v‖ = 1) :
    ∃! R : Lp X p (volume : Measure V) →L[ℝ] Lp X p (volume : Measure V),
      ‖R‖ = ‖H‖ ∧ ∀ (φ : 𝓢(V, ℝ)) (u : X),
        (R ((φ.postcompCLM (toSpanSingleton ℝ u)).toLp p volume) : V → X) =ᵐ[volume]
          fun x ↦ (𝓕⁻ (fun ξ ↦ a.regularizedRieszSymbol v ξ *
            𝓕 (fun y : V ↦ (φ y : ℂ)) ξ) x).re • u := by
  have hR := (fourierMultiplierBound_norm_toNNReal hm).regularizedRiesz_of_hilbert
    (Fact.out : 1 ≤ p) a v
  obtain ⟨T, R, -, -, hT, hRT⟩ := hR.exists_extension_and_real_restriction
    (.of_forall fun ξ ↦ by simp)
  have ht := R.apply_real_schwartz_smul_of_fourier T (by
    simpa only [smul_apply, id_apply] using hT) (fun f ↦ (hRT f).symm)
  refine ⟨R, ⟨R.norm_eq_hilbert_of_real_regularizedRiesz H hm a hv ht hH, ht⟩, ?_⟩
  intro S hS
  apply ext_schwartzMap_smul_toLp (Fact.out : p ≠ ∞)
  intro φ u
  exact Lp.ext ((hS.2 φ u).trans (ht φ u).symm)

end ContinuousLinearMap
