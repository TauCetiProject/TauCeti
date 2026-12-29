/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.Fourier.RieszDerivative.Moments
import TauCeti.Analysis.Fourier.RieszDerivative.Symmetry
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Fractional Laplacian on real Schwartz tests

We use the real part of the Riesz derivative of order `2 * σ`. Hermitian
symmetry shows that complexifying recovers the whole inverse transform.
At nonnegative orders the result is integrable and has Fourier transform
`(2π‖ξ‖)^(2σ) • 𝓕 φ ξ`. Its mean vanishes for positive orders.
The output need not be Schwartz since the symbol can fail to be smooth at the origin.
At arbitrary real orders the inverse Fourier integral uses the Bochner convention of
zero if it diverges.
-/

public section
noncomputable section
open MeasureTheory Real Module
open scoped FourierTransform SchwartzMap ComplexConjugate

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fourier transform of a real Schwartz test multiplied by the fractional Laplacian symbol. -/
def fracLaplacianSymbol (σ : ℝ) (φ : 𝓢(E, ℝ)) (ξ : E) : ℂ :=
  ((2 * π * ‖ξ‖) ^ (2 * σ) : ℝ) • 𝓕 (φ.postcompCLM Complex.ofRealCLM) ξ

/-- The fractional Laplacian on real Schwartz tests, valued in ordinary functions. -/
def fracLaplacian (σ : ℝ) (φ : 𝓢(E, ℝ)) (x : E) : ℝ :=
  ((φ.postcompCLM Complex.ofRealCLM).rieszDeriv (2 * σ) x).re

/-- Evaluation of the weighted Fourier transform with the `2π` Fourier convention. -/
theorem fracLaplacianSymbol_apply (σ : ℝ) (φ : 𝓢(E, ℝ)) (ξ : E) :
    fracLaplacianSymbol σ φ ξ =
      ((2 * π * ‖ξ‖) ^ (2 * σ) : ℝ) • 𝓕 (φ.postcompCLM Complex.ofRealCLM) ξ :=
  (rfl)

/-- The order-zero symbol is the Fourier transform of the complexified test. -/
@[simp] theorem fracLaplacianSymbol_zero (φ : 𝓢(E, ℝ)) :
    fracLaplacianSymbol 0 φ = ⇑(𝓕 (φ.postcompCLM Complex.ofRealCLM) : 𝓢(E, ℂ)) := by
  ext ξ
  simp [fracLaplacianSymbol]

/-- The fractional Laplacian is the real part of the order-`2 * σ` Riesz derivative. -/
theorem fracLaplacian_apply (σ : ℝ) (φ : 𝓢(E, ℝ)) (x : E) :
    fracLaplacian σ φ x = ((φ.postcompCLM Complex.ofRealCLM).rieszDeriv (2 * σ) x).re :=
  (rfl)

/-- At order zero the operator is the identity. -/
@[simp] theorem fracLaplacian_zero (φ : 𝓢(E, ℝ)) : fracLaplacian 0 φ = φ := by
  ext x
  simp [fracLaplacian]

/-- The Fourier integral converges absolutely for orders above minus half the dimension.
Order zero is allowed even in dimension zero. -/
theorem integrable_fracLaplacianSymbol {σ : ℝ}
    (hσ : 0 ≤ σ ∨ -(finrank ℝ E : ℝ) < 2 * σ) (φ : 𝓢(E, ℝ)) :
    Integrable (fracLaplacianSymbol σ φ) := by
  by_cases h : σ = 0
  · subst σ
    simpa using (𝓕 (φ.postcompCLM Complex.ofRealCLM) : 𝓢(E, ℂ)).integrable (μ := volume)
  unfold fracLaplacianSymbol
  apply SchwartzMap.integrable_rieszDeriv_symbol_smul_fourier
  exact hσ.elim (fun hσ ↦ lt_of_le_of_lt (neg_nonpos.mpr (by positivity))
    (mul_pos two_pos (hσ.lt_of_ne (Ne.symm h)))) id

/-- The fractional Laplacian of a real test is uniformly continuous. -/
theorem uniformContinuous_fracLaplacian (σ : ℝ) (φ : 𝓢(E, ℝ)) :
    UniformContinuous (fracLaplacian σ φ) := by
  unfold fracLaplacian
  exact Complex.uniformContinuous_re.comp
    ((φ.postcompCLM Complex.ofRealCLM).uniformContinuous_rieszDeriv (2 * σ))

/-- The real fractional Laplacian commutes with translations at every order. -/
theorem fracLaplacian_compSubConstCLM (σ : ℝ) (φ : 𝓢(E, ℝ)) (a x : E) :
    fracLaplacian σ (φ.compSubConstCLM ℝ a) x = fracLaplacian σ φ (x - a) := by
  unfold fracLaplacian
  have h : (φ.compSubConstCLM ℝ a).postcompCLM Complex.ofRealCLM =
      (φ.postcompCLM Complex.ofRealCLM).compSubConstCLM ℂ a := by
    ext y
    simp
  rw [h, SchwartzMap.rieszDeriv_compSubConstCLM]

/-- The fractional Laplacian has finite absolute moments of any nonnegative order,
provided the moment order is strictly less than the order of the multiplier. -/
theorem integrable_norm_rpow_mul_fracLaplacian {σ β : ℝ} (hβ : 0 ≤ β)
    (hσ : β < 2 * σ) (φ : 𝓢(E, ℝ)) :
    Integrable (fun x ↦ ‖x‖ ^ β * fracLaplacian σ φ x) := by
  have hi := (φ.postcompCLM Complex.ofRealCLM).integrable_norm_rpow_mul_norm_rieszDeriv hβ hσ
  refine hi.mono' ((measurable_norm.pow_const β).aestronglyMeasurable.mul
    (uniformContinuous_fracLaplacian σ φ).continuous.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [fracLaplacian, norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)

/-- A nonnegative fractional power of the Laplacian sends Schwartz tests to L¹. -/
theorem integrable_fracLaplacian {σ : ℝ} (hσ : 0 ≤ σ) (φ : 𝓢(E, ℝ)) :
    Integrable (fracLaplacian σ φ) := by
  rcases hσ.eq_or_lt with rfl | hσ
  · simpa using φ.integrable (μ := volume)
  simpa only [Real.rpow_zero, one_mul] using integrable_norm_rpow_mul_fracLaplacian
    (le_refl 0) (by positivity : 0 < 2 * σ) φ

/-- Hermitian symmetry of the weighted Fourier transform of a real test. -/
@[simp] theorem star_fracLaplacianSymbol_neg (σ : ℝ) (φ : 𝓢(E, ℝ)) (ξ : E) :
    star (fracLaplacianSymbol σ φ (-ξ)) = fracLaplacianSymbol σ φ ξ := by
  let ψ := φ.postcompCLM Complex.ofRealCLM
  have hψ : star (ψ : E → ℂ) = ψ := by
    ext x
    simp [ψ]
  unfold fracLaplacianSymbol
  rw [norm_neg, star_smul, star_trivial, Complex.star_def, SchwartzMap.fourier_coe,
    ← fourier_star_apply, hψ]

/-- The real part in the definition of the fractional Laplacian discards no information. -/
theorem ofReal_fracLaplacian (σ : ℝ) (φ : 𝓢(E, ℝ)) (x : E) :
    (fracLaplacian σ φ x : ℂ) = 𝓕⁻ (fracLaplacianSymbol σ φ) x := by
  rw [fracLaplacian_apply, SchwartzMap.rieszDeriv_apply]
  conv_lhs => simp only [← fracLaplacianSymbol_apply]
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def, star_fourierInv_apply]
  simp only [star_fracLaplacianSymbol_neg]

/-- Nonnegative order ensures continuity at zero. -/
theorem continuous_fracLaplacianSymbol {σ : ℝ} (hσ : 0 ≤ σ) (φ : 𝓢(E, ℝ)) :
    Continuous (fracLaplacianSymbol σ φ) := by
  have h : Continuous (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * σ)) :=
    Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inr (by positivity))
  exact h.smul (SchwartzMap.continuous (𝓕 (φ.postcompCLM Complex.ofRealCLM)))

/-- The Fourier transform of the fractional Laplacian is the weighted Fourier transform. -/
theorem fourier_fracLaplacian {σ : ℝ} (hσ : 0 ≤ σ) (φ : 𝓢(E, ℝ)) :
    𝓕 (fun x ↦ (fracLaplacian σ φ x : ℂ)) = fracLaplacianSymbol σ φ := by
  have hi := integrable_fracLaplacianSymbol (.inl hσ) φ
  have hi' : Integrable (fun x ↦ (fracLaplacian σ φ x : ℂ)) :=
    (integrable_fracLaplacian hσ φ).ofReal
  simp only [ofReal_fracLaplacian] at hi' ⊢
  refine (continuous_fracLaplacianSymbol hσ φ).fourier_fourierInv_eq hi ?_
  simpa only [fourierInv_eq_fourier_neg, neg_neg] using hi'.comp_neg

/-- The symbol vanishes at zero, so the fractional Laplacian has mean zero. -/
theorem integral_fracLaplacian {σ : ℝ} (hσ : 0 < σ) (φ : 𝓢(E, ℝ)) :
    ∫ x, fracLaplacian σ φ x = 0 := by
  have h := congrFun (fourier_fracLaplacian hσ.le φ) 0
  simpa [Real.fourier_apply_zero, fracLaplacianSymbol, zero_rpow (show 2 * σ ≠ 0 by positivity),
    integral_complex_ofReal] using h

end TauCeti
