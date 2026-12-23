/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.LeadingEigenvector
public import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.Minimizer
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space

/-!
# Stability of the minimizers of a linear autoencoder with one hidden unit

Let `X` be a real `n × m` data matrix whose columns are the samples, with second-moment matrix
`Σ = X Xᴴ`, and consider the linear autoencoder of hidden width `1`. If the largest eigenvalue `γ`
of `Σ` is simple, with unit eigenvector `θ`, the global minimizers of the square loss are exactly
the parameters `(A, B)` that send the data to their projections onto the line of `θ`:
`B A X = θ θᵀ X`.

This persists under perturbation of the data. Suppose that the quadratic form of `Σ` is at most
`(γ - ν) ‖u‖²` at every `u` orthogonal to `θ`, and that new data `X'`, with any number of samples,
have a second-moment matrix `Σ' = X' X'ᴴ` with `‖Σ' - Σ‖ < ν / 2` in operator norm. Then the
global minimizers for `X'` are the parameters with `B A X' = θ̂ θ̂ᵀ X'` for a unit vector `θ̂` with
`⟪θ̂, θ⟫ ≥ 0` that is close to `θ`: with `P = Σ' - Σ`,

  `‖θ̂ - θ‖ ≤ √2 ‖P θ - ⟪θ, P θ⟫ θ‖ / (ν - 2 ‖P‖)`.

This combines the description of the global minimizers under a spectral gap,
`TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff`, with the Davis–Kahan theorem for the
leading eigenvector, `Matrix.IsHermitian.leading_eigenvector_perturbation`: the principal
projection of a simple top eigenvalue is the rank-one projection onto its eigenvector
(`Matrix.IsHermitian.principalProjection_eq_rankOneHermitianProjector`).

## Main statements

* `TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff_vecMulVec`: if exactly one eigenvalue
  of `X Xᴴ` is at least the eigenvalue `γ` of the unit eigenvector `v`, the global minimizers of
  the width-one network are the parameters with `B A X = v vᵀ X`.
* `TauCeti.Neuromanifold.rankOne_minimizers_perturbation`: the global minimizers for the data `X`
  and for perturbed data `X'` are described by unit vectors `θ` and `θ̂` obeying the Davis–Kahan
  bound.

## References

* Yi Zhou and Yingbin Liang, *Critical points of neural networks: analytical forms and landscape
  properties*, arXiv:1710.11205v1 (2017), Proposition 2.
* C. Davis, W. M. Kahan, *The rotation of eigenvectors by a perturbation. III*,
  SIAM J. Numer. Anal. **7** (1970), 1–46.
* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019, Theorem 8.5.
-/

public section

open Finset Matrix
open scoped RealInnerProductSpace

namespace TauCeti.Neuromanifold

variable {n : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- **The global minimizers for one hidden unit.** Let `v` be a unit eigenvector of `X Xᴴ` for an
eigenvalue `γ` such that exactly one eigenvalue of `X Xᴴ`, counted with multiplicity, is at least
`γ`: `γ` is the largest eigenvalue, and it is simple. Then a parameter `(A, B)` of the linear
autoencoder of hidden width `1` is a global minimizer of the square loss exactly when the network
sends the data to their projections onto the line of `v`: `B A X = v vᵀ X`. -/
theorem isMinOn_linearAutoencoderLoss_iff_vecMulVec {X : Matrix (Fin n) ι ℝ} {v : Fin n → ℝ}
    (hv : v ⬝ᵥ v = 1) {γ : ℝ} (hγ : (X * Xᴴ) *ᵥ v = γ • v)
    (hc : #{i | γ ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} = 1)
    {q : Matrix (Fin 1) (Fin n) ℝ × Matrix (Fin n) (Fin 1) ℝ} :
    IsMinOn (linearAutoencoderLoss X) Set.univ q ↔ q.2 * q.1 * X = vecMulVec v v * X := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  have hP : (X * Xᴴ).principalProjection γ = vecMulVec v v := by
    rw [(isHermitian_mul_conjTranspose_self X).principalProjection_eq_rankOneHermitianProjector
      hv0 (μ := γ) (by simpa using hγ) le_rfl hc, rankOneHermitianProjector_def]
    simp [hv]
  rw [isMinOn_linearAutoencoderLoss_iff hc, hP]

/-- A unit vector `θ` of `EuclideanSpace` that is an eigenvector of the matrix operator of `X Xᴴ`
satisfies the hypotheses on `v` of `isMinOn_linearAutoencoderLoss_iff_vecMulVec`. -/
private theorem isMinOn_linearAutoencoderLoss_iff_vecMulVec_euclidean {X : Matrix (Fin n) ι ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) {γ : ℝ}
    (hγ : toEuclideanCLM (𝕜 := ℝ) (X * Xᴴ) θ = γ • θ)
    (hc : #{i | γ ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} = 1)
    {q : Matrix (Fin 1) (Fin n) ℝ × Matrix (Fin n) (Fin 1) ℝ} :
    IsMinOn (linearAutoencoderLoss X) Set.univ q ↔
      q.2 * q.1 * X = vecMulVec θ.ofLp θ.ofLp * X := by
  refine isMinOn_linearAutoencoderLoss_iff_vecMulVec ?_ ?_ hc
  · simpa [hθ] using EuclideanSpace.star_dotProduct_self_eq_norm_sq θ
  · simpa using congrArg WithLp.ofLp hγ

/-- **Stability of the minimizers for one hidden unit.** Let `θ` be a unit eigenvector of
`Σ = X Xᴴ` for `γ`, with the quadratic form of `Σ` at most `(γ - ν) ‖u‖²` at every `u` orthogonal
to `θ`, and let new data `X'` have `‖P‖ < ν / 2` for `P = X' X'ᴴ - Σ`, read as an operator on
`EuclideanSpace`. Then the global minimizers of the square loss of the linear autoencoder of hidden
width `1` on `X` are the parameters with `B A X = θ θᵀ X`, and there is a unit vector `θ̂` with
`⟪θ̂, θ⟫ ≥ 0` and `‖θ̂ - θ‖ ≤ √2 ‖P θ - ⟪θ, P θ⟫ θ‖ / (ν - 2 ‖P‖)` such that the global minimizers
on `X'` are the parameters with `B A X' = θ̂ θ̂ᵀ X'`. -/
theorem rankOne_minimizers_perturbation {X : Matrix (Fin n) ι ℝ} {X' : Matrix (Fin n) ι' ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) {γ ν : ℝ}
    (hγ : toEuclideanCLM (𝕜 := ℝ) (X * Xᴴ) θ = γ • θ)
    (hgap : ∀ u, ⟪u, θ⟫ = 0 → ⟪u, toEuclideanCLM (𝕜 := ℝ) (X * Xᴴ) u⟫ ≤ (γ - ν) * ‖u‖ ^ 2)
    (hP : ‖toEuclideanCLM (𝕜 := ℝ) (X' * X'ᴴ - X * Xᴴ)‖ < ν / 2) :
    (∀ q : Matrix (Fin 1) (Fin n) ℝ × Matrix (Fin n) (Fin 1) ℝ,
      IsMinOn (linearAutoencoderLoss X) Set.univ q ↔
        q.2 * q.1 * X = vecMulVec θ.ofLp θ.ofLp * X) ∧
    ∃ θh : EuclideanSpace ℝ (Fin n), ‖θh‖ = 1 ∧ 0 ≤ ⟪θh, θ⟫ ∧
      ‖θh - θ‖ ≤ √2 * ‖toEuclideanCLM (𝕜 := ℝ) (X' * X'ᴴ - X * Xᴴ) θ -
          ⟪θ, toEuclideanCLM (𝕜 := ℝ) (X' * X'ᴴ - X * Xᴴ) θ⟫ • θ‖ /
        (ν - 2 * ‖toEuclideanCLM (𝕜 := ℝ) (X' * X'ᴴ - X * Xᴴ)‖) ∧
      ∀ q : Matrix (Fin 1) (Fin n) ℝ × Matrix (Fin n) (Fin 1) ℝ,
        IsMinOn (linearAutoencoderLoss X') Set.univ q ↔
          q.2 * q.1 * X' = vecMulVec θh.ofLp θh.ofLp * X' := by
  have hν : 0 < ν := by linarith [norm_nonneg (toEuclideanCLM (𝕜 := ℝ) (X' * X'ᴴ - X * Xᴴ))]
  -- The gap makes `γ` the only eigenvalue of `X Xᴴ` that is at least `γ`.
  have hc : #{i | γ ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} = 1 := by
    refine (isHermitian_mul_conjTranspose_self X).card_le_eigenvalues_eq_one
      (θ := θ) (γ := γ) (by rintro rfl; simp at hθ) (by simpa using hγ) le_rfl
      fun u hu hu0 ↦ ?_
    have hu := hgap u (by simpa using hu)
    have hpos : 0 < ‖u‖ ^ 2 := by positivity
    simp only [RCLike.re_to_real]
    nlinarith
  -- Davis–Kahan gives a simple top eigenvalue `γ'` of `X' X'ᴴ` with unit eigenvector `θ̂`.
  obtain ⟨θh, γ', hθh, hγ', hc', hsign, hbound⟩ :=
    (isHermitian_mul_conjTranspose_self X).leading_eigenvector_perturbation
      (isHermitian_mul_conjTranspose_self X') hθ hγ hgap hP
  exact ⟨fun _ ↦ isMinOn_linearAutoencoderLoss_iff_vecMulVec_euclidean hθ hγ hc, θh, hθh, hsign,
    hbound, fun _ ↦ isMinOn_linearAutoencoderLoss_iff_vecMulVec_euclidean hθh hγ' hc'⟩

end TauCeti.Neuromanifold
