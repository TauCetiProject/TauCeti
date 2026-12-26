/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Homogeneous.PhaseGroup
public import TauCeti.Analysis.InnerProductSpace.Complexification.Conj
public import TauCeti.Analysis.Fourier.LpSpace.Conjugation
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Conjugation on the homogeneous energy space

The isometric involution `TauCeti.complexificationConj` on the gradient completion acts by
pointwise conjugation under the Sobolev embedding. Under the weighted Fourier transform it
also reflects frequencies, just as in `MeasureTheory.Lp.fourier_star`, since the weight
`2π ‖ξ‖` is real and even.

Consequently the isometry `D = √(-Δ)` between the energy space and `L²` preserves real data.
For even real phases, including the half-wave and Schrödinger phases, conjugating the evolution
reverses time. These identities allow one complex half-wave to encode two real wave data.
-/

public section

open FourierTransform MeasureTheory Module TopologicalSpace WithLp
open scoped Distributions ENNReal ComplexConjugate

namespace TauCeti.HomogeneousH1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

-- Use these identities with `rw`. Simplifying the explicit space argument of
-- `complexificationConj` rewrites the coercion of the top open set to `Set.univ`
-- before the conjugation rules can match.
/-- Conjugation on the energy space conjugates the represented function. -/
theorem sobolevEmbeddingL_complexificationConj {q : ℝ≥0∞}
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (f : HomogeneousH1 E) :
    sobolevEmbeddingL hexp (complexificationConj _ f) = star (sobolevEmbeddingL hexp f) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  apply Lp.ext
  filter_upwards [coeFn_sobolevEmbeddingL hexp (complexificationConj _ f),
    Lp.coeFn_star (sobolevEmbeddingL hexp f), coeFn_sobolevEmbeddingL hexp f,
    Lp.coeFn_neg (D1p0.sobolevEmbeddingTopL hexp f.ofLp.im)] with x h₁ h₂ h₃ h₄
  simp only [D1p0.coeFn_sobolevEmbeddingTopL, ← map_neg] at h₄
  rw [h₁, h₂, Pi.star_apply, h₃]
  simp only [complexificationConj_apply, Complexification.conj_re, Complexification.conj_im, h₄]
  simp

/-- Conjugation of a test function agrees with conjugation in the gradient completion. -/
theorem complexificationConj_ofTestFunctionₗ (φ : 𝓓((⊤ : Opens E), ℂ)) :
    complexificationConj _ (ofTestFunctionₗ E φ) =
      ofTestFunctionₗ E (TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap φ) := by
  have hre : TestFunction.postcompCLM Complex.reCLM
      (TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap φ) =
        TestFunction.postcompCLM Complex.reCLM φ := by ext x; simp
  have him : TestFunction.postcompCLM Complex.imCLM
      (TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap φ) =
        -TestFunction.postcompCLM Complex.imCLM φ := by ext x; simp
  apply ofLp_injective 2
  ext <;> simp [complexificationConj_apply, hre, him]

variable [Nontrivial E]

/-- Conjugation reflects and conjugates the weighted Fourier transform of energy data. -/
theorem sqrtNegLaplacianFourierEquiv_complexificationConj (f : HomogeneousH1 E) :
    sqrtNegLaplacianFourierEquiv E (complexificationConj _ f) =
      Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg (volume : Measure E))
        (star (sqrtNegLaplacianFourierEquiv E f)) := by
  have hn := Measure.measurePreserving_neg (volume : Measure E)
  refine denseRange_ofTestFunctionₗ.induction_on f (isClosed_eq
    ((sqrtNegLaplacianFourierEquiv E).continuous.comp (complexificationConj _).continuous)
    ((Lp.isometry_compMeasurePreserving hn).continuous.comp
      (continuous_star.comp (sqrtNegLaplacianFourierEquiv E).continuous))) ?_
  intro φ
  rw [complexificationConj_ofTestFunctionₗ, sqrtNegLaplacianFourierEquiv_ofTestFunctionₗ,
    sqrtNegLaplacianFourierEquiv_ofTestFunctionₗ]
  let ψ := TestFunction.toSchwartzMapCLM ℂ φ
  let ψ' := TestFunction.toSchwartzMapCLM ℂ
    (TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap φ)
  have hψ : (ψ' : E → ℂ) = star (ψ : E → ℂ) := by
    funext x
    simp [ψ, ψ']
  apply Lp.ext
  filter_upwards [ψ'.coeFn_sqrtNegLaplacianFourierToLp,
    Lp.coeFn_compMeasurePreserving (star (SchwartzMap.sqrtNegLaplacianFourierToLp ψ)) hn,
    hn.quasiMeasurePreserving.ae (Lp.coeFn_star (SchwartzMap.sqrtNegLaplacianFourierToLp ψ)),
    hn.quasiMeasurePreserving.ae ψ.coeFn_sqrtNegLaplacianFourierToLp] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, Function.comp_apply, h₃, Pi.star_apply, h₄]
  simp [SchwartzMap.fourier_coe, hψ, Real.fourier_star_apply, sqrtNegLaplacianSymbol_apply]

/-- The square root of the negative Laplacian commutes with conjugation. -/
theorem invSqrtNegLaplacian_symm_complexificationConj (f : HomogeneousH1 E) :
    invSqrtNegLaplacian.symm (complexificationConj _ f) = star (invSqrtNegLaplacian.symm f) := by
  suffices 𝓕 (invSqrtNegLaplacian.symm (complexificationConj _ f)) =
      𝓕 (star (invSqrtNegLaplacian.symm f)) from (Lp.fourierTransformₗᵢ E ℂ).injective this
  rw [Lp.fourier_star, fourier_invSqrtNegLaplacian_symm, fourier_invSqrtNegLaplacian_symm,
    sqrtNegLaplacianFourierEquiv_complexificationConj]

/-- The inverse square root of the negative Laplacian commutes with conjugation. -/
theorem complexificationConj_invSqrtNegLaplacian (g : Lp ℂ 2 (volume : Measure E)) :
    complexificationConj _ (invSqrtNegLaplacian g) = invSqrtNegLaplacian (star g) := by
  apply invSqrtNegLaplacian.symm.injective
  rw [invSqrtNegLaplacian_symm_complexificationConj, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- For an even phase, conjugation of the solution reverses time and conjugates the datum. -/
theorem complexificationConj_phasePropagator {ω : C(E, ℝ)} (hω : Function.Even ω)
    (t : ℝ) (f : HomogeneousH1 E) :
    complexificationConj _ (phasePropagator ω t f) =
      phasePropagator ω (-t) (complexificationConj _ f) := by
  apply (sqrtNegLaplacianFourierEquiv E).injective
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_
    (coeFn_sqrtNegLaplacianFourierEquiv_phasePropagator ω (-t) _).symm
  rw [sqrtNegLaplacianFourierEquiv_complexificationConj,
    sqrtNegLaplacianFourierEquiv_complexificationConj]
  have hn := Measure.measurePreserving_neg (volume : Measure E)
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (star (sqrtNegLaplacianFourierEquiv E (phasePropagator ω t f))) hn,
    Lp.coeFn_compMeasurePreserving (star (sqrtNegLaplacianFourierEquiv E f)) hn,
    hn.quasiMeasurePreserving.ae
      (Lp.coeFn_star (sqrtNegLaplacianFourierEquiv E (phasePropagator ω t f))),
    hn.quasiMeasurePreserving.ae (Lp.coeFn_star (sqrtNegLaplacianFourierEquiv E f)),
    hn.quasiMeasurePreserving.ae
      (coeFn_sqrtNegLaplacianFourierEquiv_phasePropagator ω t f)] with ξ ha hb hc hd he
  simp only [ha, hb, Function.comp_apply, hc, hd, Pi.star_apply, he, star_smul, star_phaseSymbol]
  rw [phaseSymbol_apply, phaseSymbol_apply, hω ξ]

end TauCeti.HomogeneousH1
