/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Polar.Perturbation
public import TauCeti.Analysis.Matrix.Polar.Stiefel.Basic

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Gram.Stiefel

/-!
# Perturbation of the square Stiefel polar retraction

Let `X` be a square real matrix with orthonormal columns, so an orthogonal matrix, and let `Z₁`,
`Z₂` be tangent at `X`. Every singular value of `X + Zⱼ` is at least `1`
(`Matrix.one_le_singularValues_toEuclideanLin_add_of_tangent`), so Li's perturbation bound for the
polar factor (`TauCeti.UnitarilyInvariantSeminorm.mul_map_polarFactor_sub_le_of_finrank_eq`) has
constant `2 / (1 + 1) = 1`: the polar retraction is `1`-Lipschitz in the tangent vector, for every
unitarily invariant seminorm. Matrices are measured through `Matrix.toEuclideanLin`, as for the
operator norm in `Matrix.opNorm_polarFactor_add_sub_sub_le_of_tangent`.

## References

* R.-C. Li, *New perturbation bounds for the unitary polar factor*, SIAM J. Matrix Anal. Appl.
  **16** (1995), 327–332, Theorem 1.
* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, Cambridge University Press,
  2023, §7.3, for the polar retraction.
-/

public section

open Module TauCeti

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ)
  {Z₁ Z₂ : Matrix m n ℝ}

/-- **The square polar retraction is `1`-Lipschitz in the tangent vector.** If `X` is a square
matrix with orthonormal columns and `Z₁`, `Z₂` are tangent at `X`, then for every unitarily
invariant seminorm `N`, the polar factors `Rⱼ` of `X + Zⱼ` satisfy `N(R₁ - R₂) ≤ N(Z₁ - Z₂)`. -/
theorem map_toEuclideanLin_polarFactor_add_sub_polarFactor_add_le_of_tangent
    (N : UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m))
    (hmn : Fintype.card m = Fintype.card n) (hX : Xᵀ * X = 1)
    (hZ₁ : Xᵀ * Z₁ + Z₁ᵀ * X = 0) (hZ₂ : Xᵀ * Z₂ + Z₂ᵀ * X = 0) :
    N (toEuclideanLin ((X + Z₁).polarFactor - (X + Z₂).polarFactor)) ≤
      N (toEuclideanLin (Z₁ - Z₂)) := by
  rcases Nat.eq_zero_or_pos (Fintype.card n) with hn | hn
  · -- Without columns every matrix vanishes.
    have : IsEmpty n := Fintype.card_eq_zero_iff.mp hn
    rw [Subsingleton.elim ((X + Z₁).polarFactor - (X + Z₂).polarFactor) 0, map_zero, map_zero]
    exact apply_nonneg N _
  have hinj {Z : Matrix m n ℝ} (hZ : Xᵀ * Z + Zᵀ * X = 0) :=
    (injective_toEuclideanLin_iff _).2 (X.add_mulVec_injective_of_tangent hX hZ)
  have hσ {Z : Matrix m n ℝ} (hZ : Xᵀ * Z + Zᵀ * X = 0) :
      1 ≤ (toEuclideanLin (X + Z)).singularValues
        (finrank ℝ (EuclideanSpace ℝ n) - 1) :=
    X.one_le_singularValues_toEuclideanLin_add_of_tangent hX hZ
      (by rw [finrank_euclideanSpace]; omega)
  have h := N.mul_map_polarFactor_sub_le_of_finrank_eq (hinj hZ₁) (hinj hZ₂)
    (by rw [finrank_euclideanSpace, finrank_euclideanSpace, hmn])
  rw [← map_sub, add_sub_add_left_eq_sub, ← toEuclideanLin_polarFactor,
    ← toEuclideanLin_polarFactor, ← map_sub] at h
  nlinarith [hσ hZ₁, hσ hZ₂, apply_nonneg N (toEuclideanLin
    ((X + Z₁).polarFactor - (X + Z₂).polarFactor))]

end Matrix
