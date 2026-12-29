/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.Fourier.RieszDerivative.Moments
public import TauCeti.Analysis.Fourier.RieszDerivative.Even
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.RieszDerivative.Symmetry
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Fractional Laplacian on real Schwartz tests

We define `(-Δ)^σ` by taking the real part of the Riesz derivative of order `2 * σ`.
Hermitian symmetry shows that complexifying recovers the whole inverse transform.
For `σ ≥ 0` the result is integrable and has Fourier transform
`(2π‖ξ‖)^(2σ) • 𝓕 φ ξ`. Its mean vanishes for `σ > 0`.
The output need not be Schwartz since the symbol can fail to be smooth at the origin.
At natural powers we recover the iterated negative Laplacian.
-/

public section
noncomputable section
open MeasureTheory Real Module
open scoped FourierTransform SchwartzMap ComplexConjugate Laplacian

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (φ : 𝓢(E, ℝ))

/-- Fourier transform of the complexified test multiplied by the symbol of `(-Δ)^σ`. -/
def fourierFracLaplacian (σ : ℝ) (ξ : E) : ℂ :=
  ((2 * π * ‖ξ‖) ^ (2 * σ) : ℝ) • 𝓕 (φ.postcompCLM Complex.ofRealCLM) ξ

/-- The fractional Laplacian `(-Δ)^σ φ` with Fourier multiplier `(2π‖ξ‖)^(2σ)`.
By convention it is zero when the inverse Fourier integral diverges. -/
def fracLaplacian (σ : ℝ) (x : E) : ℝ :=
  ((φ.postcompCLM Complex.ofRealCLM).rieszDeriv (2 * σ) x).re

/-- Evaluation of the weighted Fourier transform with the `2π` Fourier convention. -/
theorem fourierFracLaplacian_apply (σ : ℝ) (ξ : E) :
    φ.fourierFracLaplacian σ ξ =
      ((2 * π * ‖ξ‖) ^ (2 * σ) : ℝ) • 𝓕 (φ.postcompCLM Complex.ofRealCLM) ξ :=
  (rfl)

/-- At order zero the weighted Fourier transform is the transform of the complexified test. -/
@[simp] theorem fourierFracLaplacian_zero :
    φ.fourierFracLaplacian 0 = ⇑(𝓕 (φ.postcompCLM Complex.ofRealCLM) : 𝓢(E, ℂ)) := by
  ext ξ
  simp [fourierFracLaplacian]

/-- The fractional Laplacian is the real part of the order-`2 * σ` Riesz derivative. -/
theorem fracLaplacian_apply (σ : ℝ) (x : E) :
    φ.fracLaplacian σ x = ((φ.postcompCLM Complex.ofRealCLM).rieszDeriv (2 * σ) x).re :=
  (rfl)

/-- At order zero the operator is the identity. -/
@[simp] theorem fracLaplacian_zero : φ.fracLaplacian 0 = φ := by
  ext x
  simp [fracLaplacian]

/-- At natural powers the fractional Laplacian is the iterated negative Laplacian. -/
theorem fracLaplacian_natCast (n : ℕ) :
    φ.fracLaplacian n = ⇑((fun ψ : 𝓢(E, ℝ) ↦ -Δ ψ)^[n] φ) := by
  have h : Function.Semiconj (postcompCLM Complex.ofRealCLM)
      (fun ψ : 𝓢(E, ℝ) ↦ -Δ ψ) (fun ψ : 𝓢(E, ℂ) ↦ -Δ ψ) := by
    intro ψ
    rw [map_neg]
    congr 1
    ext x
    rw [postcompCLM_apply, laplacian_apply, laplacian_apply]
    exact ((ψ.smooth 2).contDiffAt.laplacian_CLM_comp_left (l := Complex.ofRealCLM)).symm
  funext x
  rw [fracLaplacian_apply, rieszDeriv_even, ← h.iterate_right n φ]
  simp

/-- The first power is the negative Laplacian. -/
@[simp] theorem fracLaplacian_one : φ.fracLaplacian 1 = ⇑(-Δ φ) := by
  simpa using φ.fracLaplacian_natCast 1

/-- The fractional Laplacian of the zero test is zero at every order. -/
@[simp] theorem zero_fracLaplacian (σ : ℝ) : (0 : 𝓢(E, ℝ)).fracLaplacian σ = 0 := by
  funext x
  simp [fracLaplacian]

/-- The fractional Laplacian commutes with real scalar multiplication at every order. -/
@[simp] theorem fracLaplacian_smul (c σ : ℝ) :
    (c • φ).fracLaplacian σ = c • φ.fracLaplacian σ := by
  funext x
  rw [fracLaplacian_apply, map_smul, ← Complex.coe_smul, rieszDeriv_smul]
  simp [fracLaplacian]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem neg_finrank_lt_two_mul {σ : ℝ}
    (hσ : 0 ≤ σ ∨ -(finrank ℝ E : ℝ) < 2 * σ) (h : σ ≠ 0) :
    -(finrank ℝ E : ℝ) < 2 * σ :=
  hσ.elim (fun hs ↦ lt_of_le_of_lt (neg_nonpos.mpr (by positivity))
    (mul_pos two_pos (hs.lt_of_ne h.symm))) id

/-- The fractional Laplacian preserves sums above minus half the dimension and at zero. -/
theorem fracLaplacian_add (ψ : 𝓢(E, ℝ)) {σ : ℝ}
    (hσ : 0 ≤ σ ∨ -(finrank ℝ E : ℝ) < 2 * σ) :
    (φ + ψ).fracLaplacian σ = φ.fracLaplacian σ + ψ.fracLaplacian σ := by
  by_cases h : σ = 0
  · subst σ
    simp
  funext x
  simp [fracLaplacian, rieszDeriv_add _ _ (neg_finrank_lt_two_mul hσ h)]

/-- The weighted transform is integrable above minus half the dimension and at zero. -/
theorem integrable_fourierFracLaplacian {σ : ℝ}
    (hσ : 0 ≤ σ ∨ -(finrank ℝ E : ℝ) < 2 * σ) :
    Integrable (φ.fourierFracLaplacian σ) := by
  by_cases h : σ = 0
  · subst σ
    simpa using (𝓕 (φ.postcompCLM Complex.ofRealCLM) : 𝓢(E, ℂ)).integrable (μ := volume)
  exact (φ.postcompCLM Complex.ofRealCLM).integrable_rieszDeriv_symbol_smul_fourier
    (neg_finrank_lt_two_mul hσ h)

/-- The fractional Laplacian of a real test is uniformly continuous. -/
theorem uniformContinuous_fracLaplacian (σ : ℝ) :
    UniformContinuous (φ.fracLaplacian σ) :=
  Complex.uniformContinuous_re.comp
    ((φ.postcompCLM Complex.ofRealCLM).uniformContinuous_rieszDeriv (2 * σ))

/-- The real fractional Laplacian commutes with translations at every order. -/
@[simp] theorem fracLaplacian_compSubConstCLM (σ : ℝ) (a x : E) :
    (φ.compSubConstCLM ℝ a).fracLaplacian σ x = φ.fracLaplacian σ (x - a) := by
  unfold fracLaplacian
  have h : (φ.compSubConstCLM ℝ a).postcompCLM Complex.ofRealCLM =
      (φ.postcompCLM Complex.ofRealCLM).compSubConstCLM ℂ a := by
    ext y
    simp
  rw [h, rieszDeriv_compSubConstCLM]

/-- For positive `σ` the fractional Laplacian has finite absolute moments for
`-dim E < β < 2σ`, also for `β = 0` in dimension zero. -/
theorem integrable_norm_rpow_mul_fracLaplacian {σ β : ℝ} (hσ : 0 < σ)
    (hβ : 0 ≤ β ∨ -(finrank ℝ E : ℝ) < β) (hβσ : β < 2 * σ) :
    Integrable (fun x ↦ ‖x‖ ^ β * φ.fracLaplacian σ x) := by
  have hi := (φ.postcompCLM Complex.ofRealCLM).integrable_norm_rpow_mul_norm_rieszDeriv
    (mul_pos two_pos hσ) hβ hβσ
  refine hi.mono' ((measurable_norm.pow_const β).aestronglyMeasurable.mul
    (φ.uniformContinuous_fracLaplacian σ).continuous.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [fracLaplacian, norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)

/-- A nonnegative fractional power of the negative Laplacian sends Schwartz tests to L¹. -/
theorem integrable_fracLaplacian {σ : ℝ} (hσ : 0 ≤ σ) :
    Integrable (φ.fracLaplacian σ) :=
  ((φ.postcompCLM Complex.ofRealCLM).integrable_rieszDeriv (mul_nonneg two_pos.le hσ)).re

/-- Hermitian symmetry of the weighted Fourier transform of a real test. -/
@[simp] theorem conj_fourierFracLaplacian_neg (σ : ℝ) (ξ : E) :
    conj (φ.fourierFracLaplacian σ (-ξ)) = φ.fourierFracLaplacian σ ξ := by
  have h : star (φ.postcompCLM Complex.ofRealCLM : E → ℂ) = φ.postcompCLM Complex.ofRealCLM := by
    ext x
    simp
  unfold fourierFracLaplacian
  rw [norm_neg, ← Complex.star_def, star_smul, star_trivial, Complex.star_def,
    SchwartzMap.fourier_coe, ← fourier_star_apply, h]

/-- At every real order the complexified fractional Laplacian is the inverse Fourier
transform of `φ.fourierFracLaplacian σ`. -/
theorem ofReal_fracLaplacian (σ : ℝ) (x : E) :
    (φ.fracLaplacian σ x : ℂ) = 𝓕⁻ (φ.fourierFracLaplacian σ) x := by
  rw [fracLaplacian_apply, rieszDeriv_apply]
  exact (TauCeti.fourierInv_eq_re_of_map_neg_eq_conj (φ.fourierFracLaplacian σ)
    (fun ξ ↦ by rw [← φ.conj_fourierFracLaplacian_neg σ ξ, starRingEnd_self_apply]) x).symm

/-- Complexification identifies `(-Δ)^σ` with the Riesz derivative of order `2 * σ`. -/
theorem ofReal_fracLaplacian_eq_rieszDeriv (σ : ℝ) :
    (fun x ↦ (φ.fracLaplacian σ x : ℂ)) = (φ.postcompCLM Complex.ofRealCLM).rieszDeriv (2 * σ) := by
  funext x
  rw [ofReal_fracLaplacian, rieszDeriv_apply]
  rfl

/-- At nonnegative orders the weighted Fourier transform is continuous. -/
theorem continuous_fourierFracLaplacian {σ : ℝ} (hσ : 0 ≤ σ) :
    Continuous (φ.fourierFracLaplacian σ) :=
  (φ.postcompCLM Complex.ofRealCLM).continuous_rieszDeriv_symbol_smul_fourier
    (mul_nonneg two_pos.le hσ)

/-- At nonnegative orders the Fourier transform of the fractional Laplacian is the
weighted transform `(2π‖ξ‖)^(2σ) • 𝓕 φ ξ`. -/
theorem fourier_fracLaplacian {σ : ℝ} (hσ : 0 ≤ σ) :
    𝓕 (fun x ↦ (φ.fracLaplacian σ x : ℂ)) = φ.fourierFracLaplacian σ := by
  rw [ofReal_fracLaplacian_eq_rieszDeriv, fourier_rieszDeriv _ (mul_nonneg two_pos.le hσ)]
  rfl

/-- At positive orders the fractional Laplacian of a real Schwartz test has integral zero. -/
theorem integral_fracLaplacian {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, φ.fracLaplacian σ x = 0 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ofReal_fracLaplacian_eq_rieszDeriv,
    integral_rieszDeriv _ (mul_pos two_pos hσ), Complex.ofReal_zero]

end SchwartzMap
