/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.UMDBound
public import TauCeti.Analysis.Fourier.Multiplier.Complexification
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Lp
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Complexification

/-!
# The Hilbert transform on real UMD spaces

Finite upper and lower real-sign randomized martingale bounds on a real Banach space give a
bounded real Hilbert transform, with norm at most twice their product. Its Gaussian complex
companion has the same norm and the symbol `-i sgn ξ` on the full inverse Fourier core.
The real operator squares to minus the identity, and on real scalar Schwartz tensors it
agrees with the real part of the Fourier formula.

The constants are those of the original real space: Gaussian complexification at the matching
exponent preserves both real-sign randomized bounds. No separate UMD assumption on a
complexification is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 5.1.13 and §§5.2–5.4.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

open GaussianComplexification renaming ofRealLI → gaussianReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]

/-- The real Hilbert transform has norm at most twice the product of the original space's
real-sign randomized bounds. Its Gaussian companion has the same norm and acts on the full
inverse Fourier core; the real operator squares to minus the identity and has the usual
Fourier formula on real scalar Schwartz tensors. -/
theorem exists_real_hilbertTransform_of_randomBound {A B : ℝ≥0}
    (hA : UMD.RandomBound X false p A) (hB : UMD.RandomBound X true p B) :
    ∃ (T : Lp (GaussianComplexification p X) p (volume : Measure ℝ) →L[ℂ]
        Lp (GaussianComplexification p X) p (volume : Measure ℝ))
      (H : Lp X p (volume : Measure ℝ) →L[ℝ] Lp X p (volume : Measure ℝ)),
      ‖T‖ ≤ (2 * (A * B) : ℝ≥0) ∧ ‖H‖ = ‖T‖ ∧
      (∀ (a : ℝ → GaussianComplexification p X) (_ha : Integrable a)
        (hap : MemLp (𝓕⁻ a) p volume),
        (T (hap.toLp (𝓕⁻ a)) : ℝ → GaussianComplexification p X) =ᵐ[volume]
          𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • a ξ)) ∧
      (∀ f, T ((gaussianReal (p := p)).compLpₗᵢ p volume f) =
        (gaussianReal (p := p)).compLpₗᵢ p volume (H f)) ∧
      H.comp H = -ContinuousLinearMap.id ℝ (Lp X p (volume : Measure ℝ)) ∧
      ∀ (φ : SchwartzMap ℝ ℝ) (u : X),
        (H ((φ.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ u)).toLp p volume) : ℝ → X)
          =ᵐ[volume] fun x ↦
            (𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ *
              𝓕 (fun y : ℝ ↦ (φ y : ℂ)) ξ) x).re • u := by
  have hb := fourierMultiplierBound_hilbert_two_mul_of_randomBound
    hA.gaussianComplexification hB.gaussianComplexification (Fact.out : p ≠ ∞)
  obtain ⟨T, H, hnorm, hnormH, hT, hH⟩ := hb.exists_extension_and_real_restriction
    (.of_forall fun ξ ↦ by simp [rieszSymbol_neg_right])
  refine ⟨T, H, hnorm, hnormH, hT, (fun f ↦ (hH f).symm), ?_, ?_⟩
  · have hsquare := T.comp_self_eq_neg_id_of_hilbert (Fact.out : p ≠ ∞) hT
    apply ContinuousLinearMap.ext
    intro f
    apply ((gaussianReal (p := p)).compLpₗᵢ p volume).injective
    calc
      (gaussianReal (p := p)).compLpₗᵢ p volume (H (H f)) =
          T (T ((gaussianReal (p := p)).compLpₗᵢ p volume f)) := by rw [hH, hH]
      _ = -(gaussianReal (p := p)).compLpₗᵢ p volume f :=
        DFunLike.congr_fun hsquare _
      _ = (gaussianReal (p := p)).compLpₗᵢ p volume (-f) := (map_neg _ _).symm
  · exact H.apply_real_schwartz_smul_of_fourier T hT (fun f ↦ (hH f).symm)

end TauCeti
