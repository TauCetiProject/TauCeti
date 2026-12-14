/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.LinearChangeOfVariables
public import TauCeti.Analysis.Fourier.Multiplier.Prod
public import TauCeti.Analysis.Fourier.RieszTransform.NormLowerBound
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Directional Hilbert multiplier norms

The Hilbert symbol along a unit direction in any finite-dimensional real inner product
space has exactly the same multiplier norm as the line Hilbert symbol. Orthogonal splitting
identifies its frequency variable with a real coordinate and an unused orthogonal coordinate.
The equality holds for arbitrary complex Banach fibres and allows infinite norms.

Together with the stretching limit of Riesz symbols, this gives the line Hilbert norm as
a lower bound for each unit-direction Riesz multiplier norm, including regularized symbols.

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
@[simp]
theorem fourierMultiplierBound_directionalHilbert_iff (hp : p ≠ 0) {v : V}
    (hv : ‖v‖ = 1) :
    FourierMultiplierBound p
        (fun ξ : V ↦ rieszSymbol (1 : ℝ) ⟪ξ, v⟫ • ContinuousLinearMap.id ℂ X) C ↔
      FourierMultiplierBound p
        (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C := by
  let K := ℝ ∙ v
  let A : WithLp 2 (ℝ × Kᗮ) ≃ₗᵢ[ℝ] V :=
    (LinearIsometryEquiv.withLpProdCongr 2
      (LinearIsometryEquiv.toSpanUnitSingleton v hv)
      (LinearIsometryEquiv.refl ℝ Kᗮ)).trans K.orthogonalDecomposition.symm
  have hA (ξ : WithLp 2 (ℝ × Kᗮ)) : ⟪A ξ, v⟫ = ξ.fst := by
    have horth : ⟪(ξ.snd : V), v⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp ξ.snd.property
    simp [A, LinearIsometryEquiv.withLpProdCongr_apply,
      Submodule.orthogonalDecomposition_symm_apply, inner_add_left,
      real_inner_smul_left, hv, horth]
  rw [← fourierMultiplierBound_comp_linearIsometryEquiv_iff
    (fun ξ : V ↦ rieszSymbol (1 : ℝ) ⟪ξ, v⟫ • ContinuousLinearMap.id ℂ X) A]
  simpa only [Function.comp_def, hA] using
    (fourierMultiplierBound_prod_fst_iff (D := Kᗮ) (X := X) (Y := X)
      (m := fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) hp)

/-- The directional Hilbert multiplier in a unit direction has the line Hilbert norm,
with no assumption that either norm is finite. -/
@[simp]
theorem fourierMultiplierNorm_directionalHilbert (hp : p ≠ 0) {v : V} (hv : ‖v‖ = 1) :
    fourierMultiplierNorm p
        (fun ξ : V ↦ rieszSymbol (1 : ℝ) ⟪ξ, v⟫ • ContinuousLinearMap.id ℂ X) =
      fourierMultiplierNorm p
        (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) := by
  simp only [fourierMultiplierNorm_def, iInf_subtype,
    fourierMultiplierBound_directionalHilbert_iff hp hv]

/-- The line Hilbert multiplier norm is no larger than any unit-direction Riesz multiplier
norm on a Euclidean space, for arbitrary complex Banach fibres. -/
theorem fourierMultiplierNorm_hilbert_le_riesz (hp : p ≠ 0) {v : V} (hv : ‖v‖ = 1) :
    fourierMultiplierNorm p
        (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ≤
      fourierMultiplierNorm p (fun ξ : V ↦ rieszSymbol v ξ • ContinuousLinearMap.id ℂ X) := by
  rw [← fourierMultiplierNorm_directionalHilbert hp hv]
  exact fourierMultiplierNorm_directionalHilbert_le_riesz hp hv

/-- Nonnegative regularization of a unit-direction Riesz symbol cannot lower its multiplier
norm below the line Hilbert norm. -/
theorem fourierMultiplierNorm_hilbert_le_regularizedRiesz (hp : p ≠ 0) (a : ℝ≥0)
    {v : V} (hv : ‖v‖ = 1) :
    fourierMultiplierNorm p
        (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ≤
      fourierMultiplierNorm p
        (fun ξ : V ↦ NNReal.regularizedRieszSymbol a v ξ • ContinuousLinearMap.id ℂ X) :=
  (fourierMultiplierNorm_hilbert_le_riesz hp hv).trans
    (fourierMultiplierNorm_riesz_le_regularizedRiesz hp a v)

end TauCeti
