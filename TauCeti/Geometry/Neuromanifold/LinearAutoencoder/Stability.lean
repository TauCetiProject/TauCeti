/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.InnerProductSpace.LeadingEigenvector.Basic
public import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.Loss
import TauCeti.Analysis.InnerProductSpace.LeadingEigenvector.Perturbation
import TauCeti.Analysis.Matrix.Eigenvalues.PrincipalProjection
import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.Minimizer

/-!
# Stability of the minimizers of a linear autoencoder of hidden width one

Let `X` be a real `n × m` data matrix whose columns are the samples, with second-moment matrix
`Σ = X Xᴴ`. For hidden width one, if `Σ` has a leading unit eigenvector `θ` that is unique up to
sign, the global minimizers of the square loss are exactly the parameters `(A, B)` with
`B A X = θ θᵀ X`: the network projects the data onto the first principal axis.

If moreover `Σ θ = γ θ` with a spectral gap `ν`, that is `⟪u, Σ u⟫ ≤ (γ - ν) ‖u‖²` for every
`u ⟂ θ`, and new data `X'` have a second-moment matrix `Σ'` with `‖Σ' - Σ‖ < ν / 2` in operator
norm, then the minimizers for `X'` are described in the same way by a unit vector `θ̂` with
`⟪θ̂, θ⟫ ≥ 0` and `‖θ̂ - θ‖ ≤ √2 ‖P θ - ⟪θ, P θ⟫ θ‖ / (ν - 2 ‖P‖)`, where `P = Σ' - Σ`: the
first principal axis learned by the network moves by at most the Davis–Kahan bound.

The minimizers are described by `TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff` at the
threshold `c = ⟪θ, Σ θ⟫`. A leading unit eigenvector that is unique up to sign is a simple top
eigenvector (`LinearMap.IsLeadingUnitEigenvector.mem_span_singleton_of_apply_eq_smul`), so the
principal projection at that threshold is `θ θᵀ` and exactly one eigenvalue reaches it
(`Matrix.IsHermitian.principalProjection_eq_vecMulVec`). The Davis–Kahan theorem
`IsSelfAdjoint.leading_eigenvector_perturbation` supplies `θ̂` and its uniqueness up to sign for
`Σ'`; applied with the zero perturbation it gives the uniqueness for `Σ` itself.

## Main statements

* `TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff_of_isLeadingUnitEigenvector`: for
  hidden width one and a leading unit eigenvector `θ` of `X Xᴴ` unique up to sign, the global
  minimizers are the parameters with `B A X = θ θᵀ X`.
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

open Matrix
open scoped RealInnerProductSpace

namespace TauCeti.Neuromanifold

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- **The minimizers for one hidden unit.** If `θ` is a leading unit eigenvector of `X Xᴴ`, unique
up to sign, then a parameter `(A, B)` of the linear autoencoder of hidden width one is a global
minimizer of the square loss exactly when `B A X = θ θᵀ X`. -/
theorem isMinOn_linearAutoencoderLoss_iff_of_isLeadingUnitEigenvector {X : Matrix (Fin n) ι ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : (toEuclideanLin (X * Xᴴ)).IsLeadingUnitEigenvector θ)
    (huniq : ∀ u, (toEuclideanLin (X * Xᴴ)).IsLeadingUnitEigenvector u → u = θ ∨ u = -θ)
    {q : Matrix (Fin 1) (Fin n) ℝ × Matrix (Fin n) (Fin 1) ℝ} :
    IsMinOn (linearAutoencoderLoss X) Set.univ q ↔ q.2 * q.1 * X = vecMulVec ⇑θ ⇑θ * X := by
  have hS := isHermitian_mul_conjTranspose_self X
  -- `θ` is an eigenvector for the largest eigenvalue `⟪θ, Σ θ⟫`, which is simple.
  have hγ : toEuclideanLin (X * Xᴴ) θ = ⟪θ, toEuclideanLin (X * Xᴴ) θ⟫ • θ :=
    hθ.apply_eq_smul (isSymmetric_toEuclideanLin_iff.mpr hS)
  have hspan (μ : ℝ) (hμ : ⟪θ, toEuclideanLin (X * Xᴴ) θ⟫ ≤ μ) (v : EuclideanSpace ℝ (Fin n))
      (hv : toEuclideanLin (X * Xᴴ) v = μ • v) : v ∈ ℝ ∙ θ :=
    hθ.mem_span_singleton_of_apply_eq_smul huniq hv hμ
  rw [isMinOn_linearAutoencoderLoss_iff
      (hS.card_filter_le_eigenvalues_eq_one
        (norm_ne_zero_iff.1 (hθ.norm_eq_one ▸ one_ne_zero)) hγ le_rfl hspan),
    hS.principalProjection_eq_vecMulVec hθ.norm_eq_one hγ le_rfl hspan, star_trivial]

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
  have hSig : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℝ) (X * Xᴴ)) :=
    (isHermitian_mul_conjTranspose_self X).isSelfAdjoint.map _
  have hSig' : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℝ) (X' * X'ᴴ - X * Xᴴ)) :=
    ((isHermitian_mul_conjTranspose_self X').sub
      (isHermitian_mul_conjTranspose_self X)).isSelfAdjoint.map _
  have hsum : toEuclideanCLM (𝕜 := ℝ) (X * Xᴴ) + toEuclideanCLM (𝕜 := ℝ) (X' * X'ᴴ - X * Xᴴ) =
      toEuclideanCLM (𝕜 := ℝ) (X' * X'ᴴ) := by
    rw [← map_add, add_sub_cancel]
  -- Davis–Kahan with the zero perturbation: `θ` itself is the leading unit eigenvector of `Σ`,
  -- unique up to sign, since the bound `‖θ₀ - θ‖ ≤ 0` forces `θ₀ = θ`.
  have hν : 0 < ν := by linarith [norm_nonneg (toEuclideanCLM (𝕜 := ℝ) (X' * X'ᴴ - X * Xᴴ))]
  obtain ⟨θ₀, hθ₀, -, huniq₀, hdist₀⟩ := hSig.leading_eigenvector_perturbation
    (IsSelfAdjoint.zero _) hθ hγ hgap (by rw [norm_zero]; linarith)
  rw [add_zero, coe_toEuclideanCLM_eq_toEuclideanLin] at hθ₀ huniq₀
  obtain rfl : θ₀ = θ := sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using hdist₀))
  -- Davis–Kahan with the perturbation `P = X' X'ᴴ - X Xᴴ`.
  obtain ⟨θh, hθh, hsign, huniq, hdist⟩ := hSig.leading_eigenvector_perturbation hSig' hθ hγ hgap hP
  rw [hsum, coe_toEuclideanCLM_eq_toEuclideanLin] at hθh huniq
  exact ⟨θh, hθh.norm_eq_one, hsign, hdist,
    fun q ↦ isMinOn_linearAutoencoderLoss_iff_of_isLeadingUnitEigenvector hθ₀ huniq₀,
    fun q ↦ isMinOn_linearAutoencoderLoss_iff_of_isLeadingUnitEigenvector hθh huniq⟩

end TauCeti.Neuromanifold
