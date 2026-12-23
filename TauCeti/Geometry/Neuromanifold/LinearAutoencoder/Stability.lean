/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.Loss
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.Matrix.Eigenvalues.LeadingEigenvector
import TauCeti.Analysis.Matrix.Eigenvalues.PrincipalProjection
import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.Minimizer
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Stability of the minimizers of a linear autoencoder of hidden width one

Let `X` be a real `n × m` data matrix whose columns are the samples, with second-moment matrix
`Σ = X Xᴴ`. For hidden width one, if `θ` is a unit eigenvector of `Σ` for `γ` and `γ` is the only
eigenvalue of `Σ`, counted with multiplicity, that is at least `γ`, the global minimizers of the
square loss are exactly the parameters `(A, B)` with `B A X = θ θᵀ X`: the network projects the
data onto the first principal axis.

A spectral gap `ν > 0`, that is `⟪u, Σ u⟫ ≤ (γ - ν) ‖u‖²` for every `u ⟂ θ`, makes `γ` simple in
this sense. If then new data `X'` have a second-moment matrix `Σ'` with `‖Σ' - Σ‖ < ν / 2` in
operator norm, the minimizers for `X'` are described in the same way by a unit vector `θ̂` with
`⟪θ̂, θ⟫ ≥ 0` and `‖θ̂ - θ‖ ≤ √2 ‖P θ - ⟪θ, P θ⟫ θ‖ / (ν - 2 ‖P‖)`, where `P = Σ' - Σ`: the
first principal axis learned by the network moves by at most the Davis–Kahan bound.

The minimizers are described by `TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff` at the
threshold `γ`, where the principal projection is a rank-one orthogonal projection fixing `θ`, so
it is `θ θᵀ`. The eigenvalue count is `Matrix.IsHermitian.card_le_eigenvalues_eq_one` for `Σ`; for
`Σ'` it comes with `θ̂` from the Davis–Kahan theorem
`Matrix.IsHermitian.leading_eigenvector_perturbation`.

## Main statements

* `TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff_of_card_eq_one`: for hidden width one
  and a unit eigenvector `θ` of `X Xᴴ` for a simple largest eigenvalue, the global minimizers are
  the parameters with `B A X = θ θᵀ X`.
* `TauCeti.Neuromanifold.rankOne_minimizers_perturbation`: stability of these minimizers under a
  perturbation of the data whose second-moment matrix moves by less than half the spectral gap.

## References

* C. Davis, W. M. Kahan, *The rotation of eigenvectors by a perturbation. III*,
  SIAM J. Numer. Anal. **7** (1970), 1–46.
* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019, Theorem 8.5.
* Yi Zhou and Yingbin Liang, *Critical points of neural networks: analytical forms and landscape
  properties*, arXiv:1710.11205v1 (2017), Proposition 2.
-/

public section

open Finset Matrix
open scoped RealInnerProductSpace

namespace TauCeti.Neuromanifold

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- **The minimizers for one hidden unit.** If `θ` is a unit eigenvector of `X Xᴴ` for `γ`, and
exactly one eigenvalue of `X Xᴴ`, counted with multiplicity, is at least `γ`, then a parameter
`(A, B)` of the linear autoencoder of hidden width one is a global minimizer of the square loss
exactly when `B A X = θ θᵀ X`. -/
theorem isMinOn_linearAutoencoderLoss_iff_of_card_eq_one {X : Matrix (Fin n) ι ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) {γ : ℝ}
    (hγ : toEuclideanCLM (𝕜 := ℝ) (X * Xᴴ) θ = γ • θ)
    (hcard : #{i | γ ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} = 1)
    {q : Matrix (Fin 1) (Fin n) ℝ × Matrix (Fin n) (Fin 1) ℝ} :
    IsMinOn (linearAutoencoderLoss X) Set.univ q ↔ q.2 * q.1 * X = vecMulVec ⇑θ ⇑θ * X := by
  have hS := isHermitian_mul_conjTranspose_self X
  rw [isMinOn_linearAutoencoderLoss_iff hcard]
  -- The principal projection `P` at `γ` has rank one and fixes `θ`, so `P = θ θᵀ`: the difference
  -- `D = P - θ θᵀ` satisfies `Dᴴ D = D` and has trace zero.
  suffices h : (X * Xᴴ).principalProjection γ = vecMulVec ⇑θ ⇑θ by rw [h]
  have hPθ : (X * Xᴴ).principalProjection γ *ᵥ ⇑θ = ⇑θ := by
    simpa using hS.principalProjection_mulVec_of_mulVec_eq_smul γ (μ := γ) (v := ⇑θ)
      (by simpa using congrArg WithLp.ofLp hγ)
  have hθP : ⇑θ ᵥ* (X * Xᴴ).principalProjection γ = ⇑θ := by
    rw [← mulVec_transpose, transpose_principalProjection, hPθ]
  have hθθ : ⇑θ ⬝ᵥ ⇑θ = 1 := by
    simpa [hθ] using EuclideanSpace.star_dotProduct_self_eq_norm_sq θ
  have htr : ((X * Xᴴ).principalProjection γ).trace = 1 := by
    rw [Matrix.IsIdempotentElem.trace_eq_rank
      ((X * Xᴴ).isStarProjection_principalProjection γ).isIdempotentElem,
      hS.rank_principalProjection, hcard, Nat.cast_one]
  refine sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 ?_)
  rw [conjTranspose_sub, conjTranspose_principalProjection, conjTranspose_vecMulVec, star_trivial,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, principalProjection_mul_self, mul_vecMulVec,
    vecMulVec_mul, vecMulVec_mul_vecMulVec, hPθ, hθP, hθθ, one_smul, sub_self, sub_zero, trace_sub,
    htr, trace_vecMulVec, hθθ, sub_self]

/-- **Stability of the minimizers for one hidden unit.** Let `θ` be a unit eigenvector of
`Σ = X Xᴴ` for `γ`, with the spectral gap `⟪u, Σ u⟫ ≤ (γ - ν) ‖u‖²` for every `u ⟂ θ`, and let new
data `X'` have a second-moment matrix with `‖X' X'ᴴ - Σ‖ < ν / 2` in operator norm. Then the
global minimizers of the square loss of the linear autoencoder of hidden width one on `X` are the
parameters with `B A X = θ θᵀ X`, and there is a unit vector `θ̂` with `⟪θ̂, θ⟫ ≥ 0` and
`‖θ̂ - θ‖ ≤ √2 ‖P θ - ⟪θ, P θ⟫ θ‖ / (ν - 2 ‖P‖)`, where `P = X' X'ᴴ - Σ`, such that the global
minimizers on `X'` are the parameters with `B A X' = θ̂ θ̂ᵀ X'`. -/
theorem rankOne_minimizers_perturbation (X X' : Matrix (Fin n) ι ℝ)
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
  -- The gap makes `γ` the only eigenvalue of `X Xᴴ` that is at least `γ`.
  have hcard : #{i | γ ≤ hS.eigenvalues i} = 1 :=
    hS.card_le_eigenvalues_eq_one (norm_ne_zero_iff.1 (hθ ▸ one_ne_zero)) hγ le_rfl fun u hu hu0 ↦
      (hgap u hu).trans_lt (by have := norm_pos_iff.2 hu0; gcongr; linarith)
  -- Davis–Kahan gives `θ̂` and the same count for `X' X'ᴴ`.
  obtain ⟨θh, γ', hθh, hγ', hcard', hsign, hdist⟩ :=
    hS.leading_eigenvector_perturbation (isHermitian_mul_conjTranspose_self X') hθ hγ hgap hP
  exact ⟨θh, hθh, hsign, hdist,
    fun _ ↦ isMinOn_linearAutoencoderLoss_iff_of_card_eq_one hθ hγ hcard,
    fun _ ↦ isMinOn_linearAutoencoderLoss_iff_of_card_eq_one hθh hγ' hcard'⟩

end TauCeti.Neuromanifold
