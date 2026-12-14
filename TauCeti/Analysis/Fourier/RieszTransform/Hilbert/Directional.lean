/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Prod
public import TauCeti.Analysis.Fourier.RieszTransform.Basic

/-!
# Directional Hilbert multiplier norms

The Hilbert symbol along a unit direction in any finite-dimensional real inner product
space has exactly the same multiplier norm as the line Hilbert symbol. Orthogonal splitting
identifies its frequency variable with a real coordinate and an unused orthogonal coordinate.
The equality holds for arbitrary complex Banach fibres and allows infinite norms.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.5 (directional Hilbert transforms and Riesz norm comparisons).
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

variable {V X : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} {C : ℝ≥0}

/-- A directional Hilbert symbol in a unit direction has exactly the same admissible
multiplier constants as the line Hilbert symbol, at every nonzero exponent. -/
theorem fourierMultiplierBound_directionalHilbert_iff (hp : p ≠ 0) {v : V}
    (hv : ‖v‖ = 1) :
    FourierMultiplierBound p
        (fun ξ : V ↦ rieszSymbol (1 : ℝ) ⟪ξ, v⟫ • ContinuousLinearMap.id ℂ X) C ↔
      FourierMultiplierBound p
        (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C := by
  exact fourierMultiplierBound_comp_inner_iff hp hv
    (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X)

/-- The directional Hilbert multiplier in a unit direction has the line Hilbert norm,
with no assumption that either norm is finite. -/
theorem fourierMultiplierNorm_directionalHilbert (hp : p ≠ 0) {v : V} (hv : ‖v‖ = 1) :
    fourierMultiplierNorm p
        (fun ξ : V ↦ rieszSymbol (1 : ℝ) ⟪ξ, v⟫ • ContinuousLinearMap.id ℂ X) =
      fourierMultiplierNorm p
        (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) := by
  exact fourierMultiplierNorm_comp_inner hp hv
    (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X)

end TauCeti
