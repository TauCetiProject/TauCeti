/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.FiniteElementPrecision
public import TauCeti.Probability.Malliavin.Isonormal

/-!
# Gaussian laws of finite-element weights

In the finite-element approximation of the stochastic partial differential equation
`(κ² - Δ)^{α/2} x = 𝒲` driven by white noise `𝒲`, the field is approximated by
`∑ᵢ wᵢ ψᵢ` for basis functions `ψᵢ`, and the weights `w` solve the linear system `K w = (𝒲 ψᵢ)ᵢ`,
where `K = κ² C + G` is built from the mass matrix `C` and the stiffness matrix `G`. Modelling
white noise as an isonormal process `W` on a real inner product space `H`, the right-hand side
`(W ψᵢ)ᵢ` is centred Gaussian with the Gram matrix of the `ψᵢ` as covariance, so the weights are
Gaussian with an explicit precision. Iterating the equation with the mass matrix multiplies the
precision on the left by `K C⁻¹` and on the right by `C⁻¹ K`, `Q_{α+2} = K C⁻¹ Q_α C⁻¹ K`,
which is the recursion defining `TauCeti.femPrecision K C α`. This identifies
`femPrecision K C α` as the precision of the weights of the order-`α` approximation, the
Gaussian Markov random field that replaces the Matérn field.

## Main results

* `TauCeti.IsIsonormal.hasLaw_galerkinWeights`: for symmetric `K`, the weights
  `K⁻¹ (W ψᵢ)ᵢ` have law `N(0, K⁻¹ M K⁻¹)`, where `M` is the Gram matrix of `ψ`.
* `TauCeti.IsIsonormal.hasLaw_galerkinWeights_gram`: when the system matrix is the Gram matrix
  `M` of the test vectors themselves, the weights have law `N(0, M⁻¹)`, that is `N(0, Q₁⁻¹)`
  for `Q₁ = K = M`. This is the least-squares approximation: take `ψᵢ = (κ² - Δ)^{1/2} φᵢ` for
  basis functions `φᵢ`, so that `gram ℝ ψ = K`.
* `TauCeti.IsIsonormal.hasLaw_galerkinWeights_femPrecision_two`: for linearly independent `ψ`,
  so that the mass matrix `C = M` is invertible (the Galerkin approximation), the weights have
  law `N(0, Q₂⁻¹)` with `Q₂ = K C⁻¹ K`.
* `TauCeti.Probability.hasLaw_femPrecision_add_two`: **the iterated equation**. For symmetric
  `K` and `C` with `C` invertible, if `w ~ N(0, Q_α⁻¹)` then `K⁻¹ C w ~ N(0, Q_{α+2}⁻¹)`.

## References

* F. Lindgren, H. Rue and J. Lindström, An explicit link between Gaussian fields and Gaussian
  Markov random fields: the stochastic partial differential equation approach, *J. R. Stat.
  Soc. Ser. B* 73 (2011), 423–498, Theorem 2, p. 451.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace IsIsonormal

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {P : Measure Ω} {W : H → Ω → ℝ}

/-- **Galerkin weights are Gaussian.** For an isonormal process `W` on `H`, vectors `ψ i ∈ H`
with Gram matrix `M = gram ℝ ψ`, and a symmetric matrix `K`, the weights `K⁻¹ (W (ψ i))ᵢ` have
law `N(0, K⁻¹ M K⁻¹)`. For singular `K` both sides are the point mass at `0`, through Mathlib's
junk inverse `K⁻¹ = 0`. -/
theorem hasLaw_galerkinWeights (hW : IsIsonormal W P) (ψ : ι → H) {K : Matrix ι ι ℝ}
    (hK : K.IsSymm) :
    HasLaw (fun ω ↦ K⁻¹ *ᵥ fun i ↦ W (ψ i) ω)
      (Probability.gaussianLaw 0 (K⁻¹ * gram ℝ ψ * K⁻¹)) P := by
  simpa [transpose_nonsing_inv, hK.eq] using
    (hW.hasLaw_gaussianLaw_gram ψ).mulVec_gaussianLaw (posSemidef_gram ℝ ψ) K⁻¹

/-- **The least-squares weights.** When the system matrix is the Gram matrix `M` of `ψ` itself,
the weights `M⁻¹ (W (ψ i))ᵢ` have law `N(0, M⁻¹)`: their precision is `Q₁ = K = M`. No linear
independence of `ψ` is needed, since for singular `M` both sides are the point mass at `0`. -/
theorem hasLaw_galerkinWeights_gram (hW : IsIsonormal W P) (ψ : ι → H) :
    HasLaw (fun ω ↦ (gram ℝ ψ)⁻¹ *ᵥ fun i ↦ W (ψ i) ω)
      (Probability.gaussianLaw 0 (gram ℝ ψ)⁻¹) P := by
  have h := hW.hasLaw_galerkinWeights ψ (isHermitian_gram ℝ ψ).isSymm
  by_cases hM : IsUnit (gram ℝ ψ).det
  · rwa [nonsing_inv_mul _ hM, Matrix.one_mul] at h
  · simpa [nonsing_inv_apply_not_isUnit _ hM] using h

/-- **The Galerkin weights.** For linearly independent `ψ`, whose Gram matrix is the invertible
mass matrix `C = gram ℝ ψ`, and a symmetric matrix `K`, the weights `K⁻¹ (W (ψ i))ᵢ` have law
`N(0, Q₂⁻¹)`, where `Q₂ = K C⁻¹ K` is `TauCeti.femPrecision K C 2`. -/
theorem hasLaw_galerkinWeights_femPrecision_two (hW : IsIsonormal W P) {ψ : ι → H}
    (hψ : LinearIndependent ℝ ψ) {K : Matrix ι ι ℝ} (hK : K.IsSymm) :
    HasLaw (fun ω ↦ K⁻¹ *ᵥ fun i ↦ W (ψ i) ω)
      (Probability.gaussianLaw 0 (femPrecision K (gram ℝ ψ) 2)⁻¹) P := by
  have hC : IsUnit (gram ℝ ψ).det :=
    isUnit_iff_ne_zero.2 (det_gram_ne_zero_iff_linearIndependent.2 hψ)
  rw [femPrecision_two, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hC,
    ← Matrix.mul_assoc]
  exact hW.hasLaw_galerkinWeights ψ hK

end IsIsonormal

namespace Probability

/-- **The iterated equation.** For symmetric `K` and `C` with `C` invertible, if `w` has law
`N(0, Q_α⁻¹)` for the finite-element precision `Q_α = TauCeti.femPrecision K C α`, then
`K⁻¹ C w` has law `N(0, Q_{α+2}⁻¹)`. No definiteness is assumed: when `Q_α⁻¹` is not positive
semidefinite, both laws are the point mass at `0`. -/
theorem hasLaw_femPrecision_add_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K C : Matrix ι ι ℝ} (hK : K.IsSymm) (hC : C.IsSymm) (hCdet : IsUnit C.det) {α : ℕ}
    {w : Ω → ι → ℝ} (hw : HasLaw w (gaussianLaw 0 (femPrecision K C α)⁻¹) P) :
    HasLaw (fun ω ↦ (K⁻¹ * C) *ᵥ w ω) (gaussianLaw 0 (femPrecision K C (α + 2))⁻¹) P := by
  set S := (femPrecision K C α)⁻¹
  -- `(K C⁻¹ Q_α C⁻¹ K)⁻¹ = (K⁻¹ C) Q_α⁻¹ (K⁻¹ C)ᵀ`, since `K` and `C` are symmetric.
  have hcov : K⁻¹ * C * S * (K⁻¹ * C)ᵀ = (femPrecision K C (α + 2))⁻¹ := by
    simp only [femPrecision_add_two, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hCdet,
      transpose_mul, transpose_nonsing_inv, hK.eq, hC.eq, Matrix.mul_assoc, S]
  rw [← hcov]
  by_cases hS : S.PosSemidef
  · simpa using hw.mulVec_gaussianLaw hS (K⁻¹ * C)
  -- Otherwise `w` is the point mass at `0`, and so is the claimed law.
  rw [gaussianLaw_of_not_posSemidef _ hS] at hw
  have h0 : gaussianLaw 0 (K⁻¹ * C * S * (K⁻¹ * C)ᵀ) = Measure.dirac 0 := by
    by_cases hKdet : IsUnit K.det
    · refine gaussianLaw_of_not_posSemidef _ fun h ↦ hS ?_
      have hA : IsUnit (K⁻¹ * C) := (isUnit_iff_isUnit_det _).2
        (by simpa [det_mul] using (isUnit_nonsing_inv_det K hKdet).mul hCdet)
      exact hA.posSemidef_star_right_conjugate_iff.1 (by simpa [star_eq_conjTranspose] using h)
    · simp [nonsing_inv_apply_not_isUnit _ hKdet]
  have hA : Continuous fun x : ι → ℝ ↦ (K⁻¹ * C) *ᵥ x :=
    continuous_const.matrix_mulVec continuous_id
  rw [h0]
  refine (HasLaw.mk hA.aemeasurable ?_).comp hw
  rw [Measure.map_dirac' hA.measurable, mulVec_zero]

end Probability

end TauCeti
