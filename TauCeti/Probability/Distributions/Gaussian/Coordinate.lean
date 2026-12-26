/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Density
public import Mathlib.Probability.HasLaw

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian laws on coordinate space

A Gaussian vector indexed by a finite type `ι` is a random point of `ι → ℝ`. This file reads
Mathlib's `multivariateGaussian` on `EuclideanSpace ℝ ι` in coordinates, as the law
`TauCeti.Probability.gaussianLaw μ S` with mean `μ` and covariance `S`.

## Main definitions

* `TauCeti.Probability.gaussianLaw μ S` — the Gaussian law `N(μ, S)` on `ι → ℝ`.

## Main results

* `TauCeti.Probability.map_toLp_gaussianLaw` — reading `N(μ, S)` in `EuclideanSpace ℝ ι` gives
  `multivariateGaussian`;
* `TauCeti.Probability.integral_eval_gaussianLaw` and
  `TauCeti.Probability.covariance_eval_gaussianLaw` — the coordinate means and covariances
  of `N(μ, S)`;
* `TauCeti.Probability.gaussianLaw_zero_right` — `N(μ, 0)` is the point mass at `μ`;
* `TauCeti.Probability.hasLaw_toLp_gaussianLaw` and
  `TauCeti.Probability.hasLaw_toLp_sub_gaussianLaw` — the laws of the Euclidean coordinates
  and their centered version;
* `TauCeti.Probability.gaussianLaw_of_not_posSemidef` and
  `TauCeti.Probability.gaussianLaw_inv_of_not_posDef` — degenerate laws are point masses;
* `TauCeti.Probability.multivariateGaussianPDFReal_toLp` — the Gaussian density expression read
  in coordinates;
* `TauCeti.Probability.gaussianLaw_eq_withDensity` — the density of `N(μ, S)` on `ι → ℝ` for
  positive definite `S`;
* `TauCeti.Probability.map_affine_gaussianLaw` and `ProbabilityTheory.HasLaw.affine_gaussianLaw` —
  the image of `N(μ, S)` under `x ↦ A x + c` is `N(A μ + c, A S Aᵀ)`;
* `TauCeti.Probability.map_mulVec_gaussianLaw` and `ProbabilityTheory.HasLaw.mulVec_gaussianLaw` —
  the linear case `c = 0`;
* `TauCeti.Probability.map_restrict_gaussianLaw` — the coordinates of `N(μ, S)` in a finite set
  `A` have the law `N(μ_A, S_{AA})`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Gaussian law** `N(μ, S)` on `ι → ℝ`: Mathlib's `multivariateGaussian` on
`EuclideanSpace ℝ ι`, read in coordinates. As for `multivariateGaussian`, it is the point mass at
`μ` when `S` is not positive semidefinite. -/
def gaussianLaw (μ : ι → ℝ) (S : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (multivariateGaussian (WithLp.toLp 2 μ) S).map WithLp.ofLp

/-- The defining formula of `TauCeti.Probability.gaussianLaw`. -/
theorem gaussianLaw_def (μ : ι → ℝ) (S : Matrix ι ι ℝ) :
    gaussianLaw μ S = (multivariateGaussian (WithLp.toLp 2 μ) S).map WithLp.ofLp :=
  (rfl)

instance (μ : ι → ℝ) (S : Matrix ι ι ℝ) : IsGaussian (gaussianLaw μ S) :=
  isGaussian_map_equiv (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ)

/-- Reading a vector of law `N(μ, S)` on `ι → ℝ` in `EuclideanSpace ℝ ι` gives
`multivariateGaussian`. -/
@[simp]
theorem map_toLp_gaussianLaw (μ : ι → ℝ) (S : Matrix ι ι ℝ) :
    (gaussianLaw μ S).map (WithLp.toLp 2) = multivariateGaussian (WithLp.toLp 2 μ) S := by
  rw [gaussianLaw_def, ← MeasurableEquiv.coe_toLp_symm, ← MeasurableEquiv.coe_toLp,
    MeasurableEquiv.map_map_symm]

/-- Each coordinate of `N(μ, S)` has as mean the matching coordinate of `μ`. No hypothesis on
`S` is needed. -/
@[simp]
theorem integral_eval_gaussianLaw (μ : ι → ℝ) (S : Matrix ι ι ℝ) (i : ι) :
    ∫ x, x i ∂gaussianLaw μ S = μ i := by
  rw [gaussianLaw_def, integral_map (by fun_prop) (continuous_apply i).aestronglyMeasurable]
  exact integral_eval_multivariateGaussian _ S i

/-- For positive semidefinite `S`, the coordinates `x i` and `x j` of `N(μ, S)` have covariance
`S i j`. -/
theorem covariance_eval_gaussianLaw (μ : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (i j : ι) : cov[fun x ↦ x i, fun x ↦ x j; gaussianLaw μ S] = S i j := by
  rw [gaussianLaw_def, covariance_map (continuous_apply i).aestronglyMeasurable
    (continuous_apply j).aestronglyMeasurable (by fun_prop)]
  exact covariance_eval_multivariateGaussian hS i j

/-- The Gaussian law with zero covariance is the point mass at its mean. -/
@[simp]
theorem gaussianLaw_zero_right (μ : ι → ℝ) : gaussianLaw μ 0 = Measure.dirac μ := by
  rw [gaussianLaw_def, multivariateGaussian_zero_right, Measure.map_dirac' (by fun_prop)]

/-- The Gaussian density expression at a point of coordinate space, read in coordinates:
`(2π)^{-n/2} (det S)^{-1/2} exp(-(x - μ)ᵀ S⁻¹ (x - μ) / 2)`, where `n = card ι`. No hypothesis on
`S` is needed; it is a density of `N(μ, S)` only for positive definite `S`. -/
theorem multivariateGaussianPDFReal_toLp (μ : ι → ℝ) (S : Matrix ι ι ℝ) (x : ι → ℝ) :
    multivariateGaussianPDFReal (WithLp.toLp 2 μ) S (WithLp.toLp 2 x) =
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        exp (-((x - μ) ⬝ᵥ S⁻¹ *ᵥ (x - μ)) / 2) := by
  have hinner : ⟪WithLp.toLp 2 x - WithLp.toLp 2 μ,
      S⁻¹.toEuclideanLin (WithLp.toLp 2 x - WithLp.toLp 2 μ)⟫ = (x - μ) ⬝ᵥ S⁻¹ *ᵥ (x - μ) := by
    rw [← WithLp.toLp_sub, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      ContinuousLinearMap.coe_coe, Matrix.inner_toEuclideanCLM, WithLp.ofLp_toLp]
  simp only [multivariateGaussianPDFReal_def, hinner]

/-- **The density of a nondegenerate Gaussian law on `ι → ℝ`.** For positive definite `S`,
`N(μ, S)` is Lebesgue measure with density
`(2π)^{-n/2} (det S)^{-1/2} exp(-(x - μ)ᵀ S⁻¹ (x - μ) / 2)`, where `n = card ι`. -/
theorem gaussianLaw_eq_withDensity (μ : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    gaussianLaw μ S = volume.withDensity fun x ↦ ENNReal.ofReal
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        exp (-((x - μ) ⬝ᵥ S⁻¹ *ᵥ (x - μ)) / 2)) := by
  have hvol : (volume : Measure (EuclideanSpace ℝ ι)).map (MeasurableEquiv.toLp 2 (ι → ℝ)).symm =
      volume :=
    (PiLp.volume_preserving_ofLp ι).map_eq
  rw [gaussianLaw_def, multivariateGaussian_eq_withDensity hS, ← MeasurableEquiv.coe_toLp_symm,
    MeasurableEquiv.map_withDensity, hvol]
  congr 1
  funext x
  simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.toLp_apply, multivariateGaussianPDF_def,
    multivariateGaussianPDFReal_toLp]

/-- Under `gaussianLaw μ S`, passing to Euclidean space gives a random vector with law
`multivariateGaussian (toLp μ) S`. -/
theorem hasLaw_toLp_gaussianLaw (μ : ι → ℝ) (S : Matrix ι ι ℝ) :
    HasLaw (WithLp.toLp 2) (multivariateGaussian (WithLp.toLp 2 μ) S) (gaussianLaw μ S) :=
  ⟨by fun_prop, map_toLp_gaussianLaw μ S⟩

/-- The centered coordinates of `N(μ, S)` have the law `N(0, S)` on Euclidean space. -/
theorem hasLaw_toLp_sub_gaussianLaw (μ : ι → ℝ) (S : Matrix ι ι ℝ) :
    HasLaw (fun x : ι → ℝ ↦ WithLp.toLp 2 (x - μ)) (multivariateGaussian 0 S)
      (gaussianLaw μ S) := by
  have he : (fun x : ι → ℝ ↦ WithLp.toLp 2 (x - μ)) = (-WithLp.toLp 2 μ + ·) ∘ WithLp.toLp 2 := by
    funext x
    ext i
    simp [sub_eq_neg_add]
  rw [he]
  refine ⟨by fun_prop, ?_⟩
  rw [← Measure.map_map (by fun_prop) (by fun_prop), map_toLp_gaussianLaw,
    map_const_add_multivariateGaussian, neg_add_cancel]

/-- The coordinate law `gaussianLaw μ S` is the point mass at `μ` when `S` is not positive
semidefinite. -/
theorem gaussianLaw_of_not_posSemidef (μ : ι → ℝ) {S : Matrix ι ι ℝ} (hS : ¬S.PosSemidef) :
    gaussianLaw μ S = Measure.dirac μ := by
  rw [gaussianLaw_def, multivariateGaussian_of_not_posSemidef _ hS,
    Measure.map_dirac' (WithLp.measurable_ofLp 2 _)]

/-- If `Q` is not positive definite, then `Q⁻¹` is either `0` (for singular `Q`) or not positive
semidefinite, so in both cases `gaussianLaw μ Q⁻¹` is the point mass at `μ`. -/
theorem gaussianLaw_inv_of_not_posDef (μ : ι → ℝ) {Q : Matrix ι ι ℝ} (hQ : ¬Q.PosDef) :
    gaussianLaw μ Q⁻¹ = Measure.dirac μ := by
  by_cases hdet : IsUnit Q.det
  · refine gaussianLaw_of_not_posSemidef μ fun h ↦ hQ ?_
    simpa [Matrix.nonsing_inv_nonsing_inv Q hdet] using
      ((h.posDef_iff_isUnit).2 (Matrix.isUnit_nonsing_inv_det Q hdet |>
        (Matrix.isUnit_iff_isUnit_det _).2)).inv
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet, gaussianLaw_zero_right]

/-- **Affine images of a Gaussian law on coordinate space.** The image of `N(μ, S)` under
`x ↦ A x + c` is `N(A μ + c, A S Aᵀ)`. The matrix `A` may be rectangular, and no rank hypothesis is
needed. -/
@[simp]
theorem map_affine_gaussianLaw {κ : Type*} [Fintype κ] [DecidableEq κ] (μ : ι → ℝ)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (A : Matrix κ ι ℝ) (c : κ → ℝ) :
    (gaussianLaw μ S).map (fun x ↦ A *ᵥ x + c) = gaussianLaw (A *ᵥ μ + c) (A * S * Aᵀ) := by
  have h := map_affine_multivariateGaussian (WithLp.toLp 2 μ) hS A (WithLp.toLp 2 c)
  rw [Matrix.toLpLin_toLp, ← WithLp.toLp_add] at h
  have hm : Measurable fun x : ι → ℝ ↦ A *ᵥ x + c :=
    ((continuous_const.matrix_mulVec continuous_id).add continuous_const).measurable
  rw [gaussianLaw_def, gaussianLaw_def, ← h, Measure.map_map hm (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact congrArg (Measure.map · _) (funext fun x ↦ by simp)

/-- **Linear images of a Gaussian law on coordinate space.** The image of `N(μ, S)` under
`x ↦ A x` is `N(A μ, A S Aᵀ)`. -/
@[simp]
theorem map_mulVec_gaussianLaw {κ : Type*} [Fintype κ] [DecidableEq κ] (μ : ι → ℝ)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (A : Matrix κ ι ℝ) :
    (gaussianLaw μ S).map (A *ᵥ ·) = gaussianLaw (A *ᵥ μ) (A * S * Aᵀ) := by
  simpa using map_affine_gaussianLaw μ hS A 0

/-- **Marginals of a Gaussian law on coordinate space.** For positive semidefinite `S`, the
coordinates of `N(μ, S)` in a finite set `A` have the law `N(μ_A, S_{AA})`. Without positive
semidefiniteness `N(μ, S)` is the point mass at `μ`, while `S_{AA}` may still be positive
semidefinite. -/
@[simp]
theorem map_restrict_gaussianLaw (μ : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (A : Finset ι) :
    (gaussianLaw μ S).map A.restrict =
      gaussianLaw (A.restrict μ) (S.submatrix ((↑) : A → ι) ((↑) : A → ι)) := by
  -- the restriction is the matrix selecting the rows of `A`
  let M : Matrix A ι ℝ := (1 : Matrix ι ι ℝ).submatrix (↑) (Equiv.refl ι)
  have hM (x : ι → ℝ) : M *ᵥ x = A.restrict x := by
    ext a
    simp [M, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hMS : M * S * Mᵀ = S.submatrix (↑) (↑) := by
    simp only [M, Matrix.one_submatrix_mul, Matrix.transpose_submatrix, Matrix.transpose_one,
      Equiv.refl_symm]
    rw [Matrix.mul_submatrix_one (Equiv.refl ι)]
    simp
  simpa only [hM, hMS] using map_mulVec_gaussianLaw μ hS M

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A random vector of law `N(μ, S)` on `ι → ℝ`, sent through `x ↦ A x + c`, has law
`N(A μ + c, A S Aᵀ)`. -/
theorem HasLaw.affine_gaussianLaw {κ Ω : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ι → ℝ} {μ : ι → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (gaussianLaw μ S) P) (hS : S.PosSemidef) (A : Matrix κ ι ℝ) (c : κ → ℝ) :
    HasLaw (fun ω ↦ A *ᵥ X ω + c) (gaussianLaw (A *ᵥ μ + c) (A * S * Aᵀ)) P :=
  (HasLaw.mk ((continuous_const.matrix_mulVec continuous_id).add continuous_const).aemeasurable
    (map_affine_gaussianLaw μ hS A c)).comp hX

/-- A random vector of law `N(μ, S)` on `ι → ℝ`, sent through `x ↦ A x`, has law
`N(A μ, A S Aᵀ)`. -/
theorem HasLaw.mulVec_gaussianLaw {κ Ω : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ι → ℝ} {μ : ι → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (gaussianLaw μ S) P) (hS : S.PosSemidef) (A : Matrix κ ι ℝ) :
    HasLaw (fun ω ↦ A *ᵥ X ω) (gaussianLaw (A *ᵥ μ) (A * S * Aᵀ)) P :=
  (HasLaw.mk (continuous_const.matrix_mulVec continuous_id).aemeasurable
    (map_mulVec_gaussianLaw μ hS A)).comp hX

end ProbabilityTheory
