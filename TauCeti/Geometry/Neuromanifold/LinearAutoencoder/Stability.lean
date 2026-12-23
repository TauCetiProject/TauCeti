/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.Loss
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.Matrix.Eigenvalues.LeadingEigenvector
import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.Minimizer

/-!
# Stability of the minimizers of a linear autoencoder with one hidden unit

Let `X` be a real `n × m` data matrix whose columns are the samples, with second-moment matrix
`Σ = X Xᴴ`, and consider the linear autoencoder `(A, B)` of hidden width one with its square loss
`linearAutoencoderLoss X (A, B) = ‖X - B A X‖²`. Suppose that `θ` is a unit eigenvector of `Σ`
for an eigenvalue `γ` that exceeds the quadratic form of `Σ` on `θ^⟂` by a gap `ν`: the form is at
most `(γ - ν) ‖u‖²` at every `u ⟂ θ`. Let `X'` be new data whose second-moment matrix
`Σ' = X' X'ᴴ` differs from `Σ` by `P = Σ' - Σ` with `‖P‖ < ν / 2` in operator norm.

Then the global minimizers of the loss on `X` are the parameters with `B A X = θ θᵀ X`, and there
is a unit vector `θ̂` with `⟪θ̂, θ⟫ ≥ 0` and
`‖θ̂ - θ‖ ≤ √2 ‖P θ - ⟪θ, P θ⟫ θ‖ / (ν - 2 ‖P‖)` such that the global minimizers of the loss on
`X'` are the parameters with `B A X' = θ̂ θ̂ᵀ X'`. So the principal direction learned by the
network moves by at most the Davis–Kahan distance when the data move. The bound `‖P‖ < ν / 2`
cannot be relaxed to `≤`: for `Σ = diag(1, 0)`, `ν = 1` and `P = diag(-1/2, 1/2)` the matrix
`Σ' = I / 2` has a repeated largest eigenvalue, and its minimizers realize both `e₁ e₁ᵀ` and
`e₂ e₂ᵀ`.

The result combines the Davis–Kahan theorem for the leading eigenvector of a perturbed symmetric
matrix, `Matrix.IsHermitian.leading_eigenvector_perturbation`, which also shows that the largest
eigenvalue of `Σ'` is simple, with the characterization of the global minimizers for one hidden
unit and a simple largest eigenvalue,
`TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff_vecMulVec`.

## Main statements

* `TauCeti.Neuromanifold.rankOne_minimizers_perturbation`: the minimizers for `X` realize
  `θ θᵀ` on the data, and those for `X'` realize `θ̂ θ̂ᵀ` for a unit vector `θ̂` within the
  Davis–Kahan distance of `θ`.

## References

* C. Davis, W. M. Kahan, *The rotation of eigenvectors by a perturbation. III*,
  SIAM J. Numer. Anal. **7** (1970), 1–46.
* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019, Theorem 8.5.
* Pierre Baldi and Kurt Hornik, *Neural networks and principal component analysis: learning from
  examples without local minima*, Neural Networks 2(1) (1989), 53–58.
-/

public section

open Finset Matrix
open scoped RealInnerProductSpace

namespace TauCeti.Neuromanifold

variable {n : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- A unit eigenvector of `X Xᴴ` in `EuclideanSpace`, for an eigenvalue `γ` with exactly one
eigenvalue at least `γ`, determines the global minimizers for one hidden unit. -/
private theorem isMinOn_linearAutoencoderLoss_iff_vecMulVec_euclidean {X : Matrix (Fin n) ι ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) {γ : ℝ}
    (hγ : toEuclideanCLM (𝕜 := ℝ) (X * Xᴴ) θ = γ • θ)
    (hc : #{i | γ ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} = 1)
    (q : Matrix (Fin 1) (Fin n) ℝ × Matrix (Fin n) (Fin 1) ℝ) :
    IsMinOn (linearAutoencoderLoss X) Set.univ q ↔ q.2 * q.1 * X = vecMulVec ⇑θ ⇑θ * X :=
  isMinOn_linearAutoencoderLoss_iff_vecMulVec
    (by simpa [hθ] using EuclideanSpace.star_dotProduct_self_eq_norm_sq θ)
    (by simpa using congrArg WithLp.ofLp hγ) hc

/-- **Stability of the minimizers for one hidden unit.** Let `θ` be a unit eigenvector of `X Xᴴ`
for `γ`, with the quadratic form of `X Xᴴ` at most `(γ - ν) ‖u‖²` at every `u ⟂ θ`, and let the new
data `X'` satisfy `‖X' X'ᴴ - X Xᴴ‖ < ν / 2` in operator norm (which forces `ν > 0`). Then the
global minimizers of the square loss of the linear autoencoder of hidden width one on `X` are the
parameters with `B A X = θ θᵀ X`, and there is a unit vector `θ̂` with `⟪θ̂, θ⟫ ≥ 0` and
`‖θ̂ - θ‖ ≤ √2 ‖P θ - ⟪θ, P θ⟫ θ‖ / (ν - 2 ‖P‖)`, for `P = X' X'ᴴ - X Xᴴ`, such that the global
minimizers on `X'` are the parameters with `B A X' = θ̂ θ̂ᵀ X'`. -/
theorem rankOne_minimizers_perturbation (X : Matrix (Fin n) ι ℝ) (X' : Matrix (Fin n) ι' ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) {γ ν : ℝ}
    (hγ : toEuclideanCLM (𝕜 := ℝ) (X * Xᴴ) θ = γ • θ)
    (hgap : ∀ u, ⟪u, θ⟫ = 0 → ⟪u, toEuclideanCLM (𝕜 := ℝ) (X * Xᴴ) u⟫ ≤ (γ - ν) * ‖u‖ ^ 2)
    (hP : ‖toEuclideanCLM (𝕜 := ℝ) (X' * X'ᴴ - X * Xᴴ)‖ < ν / 2) :
    ∃ θh : EuclideanSpace ℝ (Fin n), ‖θh‖ = 1 ∧ 0 ≤ ⟪θh, θ⟫ ∧
      ‖θh - θ‖ ≤ √2 * ‖toEuclideanCLM (𝕜 := ℝ) (X' * X'ᴴ - X * Xᴴ) θ -
          ⟪θ, toEuclideanCLM (𝕜 := ℝ) (X' * X'ᴴ - X * Xᴴ) θ⟫ • θ‖ /
        (ν - 2 * ‖toEuclideanCLM (𝕜 := ℝ) (X' * X'ᴴ - X * Xᴴ)‖) ∧
      (∀ q : Matrix (Fin 1) (Fin n) ℝ × Matrix (Fin n) (Fin 1) ℝ,
        IsMinOn (linearAutoencoderLoss X) Set.univ q ↔ q.2 * q.1 * X = vecMulVec ⇑θ ⇑θ * X) ∧
      (∀ q : Matrix (Fin 1) (Fin n) ℝ × Matrix (Fin n) (Fin 1) ℝ,
        IsMinOn (linearAutoencoderLoss X') Set.univ q ↔
          q.2 * q.1 * X' = vecMulVec ⇑θh ⇑θh * X') := by
  have hS := isHermitian_mul_conjTranspose_self X
  have hν : 0 < ν := by linarith [norm_nonneg (toEuclideanCLM (𝕜 := ℝ) (X' * X'ᴴ - X * Xᴴ))]
  obtain ⟨θh, γ', hθh, hγ', hc', hsign, hbound⟩ :=
    hS.leading_eigenvector_perturbation (isHermitian_mul_conjTranspose_self X') hθ hγ hgap hP
  -- The gap makes `γ` the only eigenvalue of `X Xᴴ` at least `γ`, counted with multiplicity.
  have hc : #{i | γ ≤ hS.eigenvalues i} = 1 := by
    refine hS.card_le_eigenvalues_eq_one (𝕜 := ℝ) (θ := θ) (by rintro rfl; simp at hθ)
      (by simpa only [RCLike.ofReal_real_eq_id, id] using hγ) le_rfl fun u hu hu0 ↦ ?_
    have hu2 : 0 < ‖u‖ ^ 2 := by positivity
    simp only [RCLike.re_to_real]
    nlinarith [hgap u hu]
  exact ⟨θh, hθh, hsign, hbound, isMinOn_linearAutoencoderLoss_iff_vecMulVec_euclidean hθ hγ hc,
    isMinOn_linearAutoencoderLoss_iff_vecMulVec_euclidean hθh hγ' hc'⟩

end TauCeti.Neuromanifold
