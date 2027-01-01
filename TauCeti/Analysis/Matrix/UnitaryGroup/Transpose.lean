/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Transposition on the unitary group

The transpose `Uᵀ` of a unitary matrix `U` is unitary (`Matrix.UnitaryGroup.transpose`), and
`U ↦ Uᵀ` is a continuous involutive anti-automorphism of the unitary group. On Euclidean space over
`ℝ` or `ℂ`, transposition exchanges the two arguments of the inner product up to entrywise
conjugation: `⟪x, Uᵀ y⟫ = ⟪conj y, U (conj x)⟫`.

## Main results

* `Matrix.inner_transpose_toEuclideanLin`: the identity for any rectangular matrix.
* `Matrix.UnitaryGroup.inner_transpose_smul`: `⟪x, Uᵀ y⟫ = ⟪conj y, U (conj x)⟫`.
-/

public section

open scoped InnerProductSpace

namespace Matrix

/-- Transposition exchanges the two arguments of the inner product up to entrywise conjugation. -/
theorem inner_transpose_toEuclideanLin {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [RCLike 𝕜]
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) (y : EuclideanSpace 𝕜 m) :
    ⟪x, Aᵀ.toEuclideanLin y⟫_𝕜 =
      ⟪WithLp.toLp 2 (star y.ofLp), A.toEuclideanLin (WithLp.toLp 2 (star x.ofLp))⟫_𝕜 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, star_star]
  rw [dotProduct_comm, dotProduct_transpose_mulVec, dotProduct_comm]

namespace UnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The transpose of a unitary matrix `U` acts on Euclidean space by
`⟪x, Uᵀ y⟫ = ⟪conj y, U (conj x)⟫`, where `conj` is conjugation of the coordinates. -/
theorem inner_transpose_smul {𝕜 : Type*} [RCLike 𝕜] (U : unitaryGroup n 𝕜)
    (x y : EuclideanSpace 𝕜 n) :
    ⟪x, UnitaryGroup.transpose U • y⟫_𝕜 =
      ⟪WithLp.toLp 2 (star y.ofLp), U • WithLp.toLp 2 (star x.ofLp)⟫_𝕜 :=
  inner_transpose_toEuclideanLin U.val x y

end UnitaryGroup

end Matrix
