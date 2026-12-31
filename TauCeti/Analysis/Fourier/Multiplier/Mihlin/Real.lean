/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Mihlin.Isotropic
public import TauCeti.Analysis.Fourier.Multiplier.RealSchwartz.Tensor
public import TauCeti.Analysis.Normed.Module.UMD.Complexification

/-!
# Scalar Mihlin multipliers on real UMD spaces

A conjugate-symmetric scalar symbol with Mihlin bound `B` acts on real Bochner spaces
with norm at most `81 * 8^d * h^d * β^2 * B`. Here `β` is the real-sign UMD constant
of the original space. The Hilbert norm `h` is written as the multiplier norm on its
Gaussian complexification, identified with the real principal-value norm by
`fourierMultiplierNorm_hilbert_gaussianComplexification_eq_iInf`.

The sharper shape count in `MihlinBound.fourierMultiplierNorm_le` absorbs both factors
of `π / 2` from the comparison with complex phases. This step works for arbitrary
operator-valued symbols between complex spaces. Only the restriction to real inputs
requires a scalar symbol and conjugate symmetry.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 2.1, 4.2 and Theorem 5.5.10.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform SchwartzMap

namespace TauCeti.MihlinBound

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {p : ℝ} {B : ℝ≥0}

/-- **Real scalar Mihlin theorem.** Let `X` be a real UMD Banach space and `1 < p < ∞`.
For a conjugate-symmetric scalar symbol of Mihlin bound `B`, the Fourier formula on
scalar Schwartz tensors determines a unique bounded real operator on `Lᵖ(ℝᵈ, X)`.
Its norm is at most `81 * 8^d * H^d * β^2 * B`. The Mihlin bound may be tested at
any positive exponent on any nonzero complex normed space. -/
theorem exists_real_schwartz_smul_and_unique
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [Nontrivial Z]
    {q : ℝ} {m : EuclideanSpace ℝ d → ℂ}
    (hm : MihlinBound q (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ Z) B) (hq : 0 < q)
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞)
    (hs : ∀ᵐ ξ ∂volume, m (-ξ) = star (m ξ)) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    letI : Fact (ENNReal.ofReal p ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
    let H := fourierMultiplierNorm (.ofReal p) (fun ξ ↦ rieszSymbol (1 : ℝ) ξ •
      ContinuousLinearMap.id ℂ (GaussianComplexification (.ofReal p) X))
    let realizes := fun T : Lp X (.ofReal p) (volume : Measure (EuclideanSpace ℝ d)) →L[ℝ]
        Lp X (.ofReal p) (volume : Measure (EuclideanSpace ℝ d)) ↦
      ∀ (φ : 𝓢(EuclideanSpace ℝ d, ℝ)) (u : X),
        (T ((φ.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ u)).toLp (.ofReal p) volume) :
          EuclideanSpace ℝ d → X) =ᵐ[volume]
          fun x ↦ (𝓕⁻ (fun ξ ↦ m ξ * 𝓕 (fun y ↦ (φ y : ℂ)) ξ) x).re • u
    ∃ T, realizes T ∧
      ‖T‖ₑ ≤ 81 * 8 ^ Fintype.card d * H ^ Fintype.card d * UMD.beta ℝ X (.ofReal p) ^ 2 * B ∧
      ∀ S, realizes S → S = T := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have : Fact (ENNReal.ofReal p ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
  have hG : UMD.beta ℝ (GaussianComplexification (.ofReal p) X) (.ofReal p) ≠ ∞ := by
    rwa [UMD.beta_gaussianComplexification]
  have h := hm.smul_id (Y := GaussianComplexification (.ofReal p) X) hq hp.le
  have hfin := h.fourierMultiplierNorm_ne_top hp hG hG
  obtain ⟨T, hT, hu⟩ := existsUnique_real_schwartz_smul_of_fourierMultiplierNorm_ne_top hfin hs
  refine ⟨T, hT, ?_, hu⟩
  rw [T.enorm_eq_fourierMultiplierNorm_of_real_schwartz_smul hfin hs hT]
  simpa only [min_self, UMD.beta_gaussianComplexification, sq, mul_assoc] using
    h.fourierMultiplierNorm_le_beta_real hp hG hG

end TauCeti.MihlinBound
