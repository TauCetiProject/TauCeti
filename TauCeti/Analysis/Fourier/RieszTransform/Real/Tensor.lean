/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Lp
public import TauCeti.Analysis.Fourier.Multiplier.RealSchwartz.Tensor

/-!
# Identifying real Riesz transforms by scalar Schwartz tensors

Suppose the Hilbert symbol is a bounded multiplier on the Gaussian complexification of a
real Banach space. Every bounded real Hilbert realization and every bounded real regularized
Riesz realization specified on scalar Schwartz tensors have the same operator norm in each
unit direction. In every direction the tensor tests specify a unique real Riesz realization.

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

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]

namespace ContinuousLinearMap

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
  exact eNorm_eq_iff_norm_eq.mp (hRn.trans (hn.trans hHn.symm))

end ContinuousLinearMap

namespace TauCeti

/-- A bounded Gaussian Hilbert multiplier gives a unique real regularized Riesz realization
on scalar Schwartz tensors for every direction and every nonnegative regularization. -/
theorem existsUnique_real_regularizedRiesz_of_hilbert
    (hm : fourierMultiplierNorm p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ •
        ContinuousLinearMap.id ℂ (GaussianComplexification p X)) ≠ ∞)
    (a : ℝ≥0) (v : V) :
    ∃! R : Lp X p (volume : Measure V) →L[ℝ] Lp X p (volume : Measure V),
      ∀ (φ : 𝓢(V, ℝ)) (u : X),
        (R ((φ.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ u)).toLp p volume) : V → X)
          =ᵐ[volume] fun x ↦ (𝓕⁻ (fun ξ ↦ a.regularizedRieszSymbol v ξ *
            𝓕 (fun y : V ↦ (φ y : ℂ)) ξ) x).re • u := by
  have hR := (fourierMultiplierBound_norm_toNNReal hm).regularizedRiesz_of_hilbert
    (Fact.out : 1 ≤ p) a v
  exact existsUnique_real_schwartz_smul_of_fourierMultiplierNorm_ne_top
    (fourierMultiplierNorm_ne_top_iff.mpr ⟨_, hR⟩) (.of_forall fun ξ ↦ by simp)

end TauCeti
