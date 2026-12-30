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

* `Matrix.UnitaryGroup.transpose_mul`, `Matrix.UnitaryGroup.transpose_transpose`: transposition
  reverses products and is an involution.
* `Matrix.UnitaryGroup.continuous_transpose`: transposition is continuous.
* `Matrix.UnitaryGroup.inner_transpose_smul`: `⟪x, Uᵀ y⟫ = ⟪conj y, U (conj x)⟫`.
-/

public section

open scoped InnerProductSpace

namespace Matrix.UnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

section Algebra

variable {α : Type*} [CommRing α] [StarRing α]

/-- Transposition of unitary matrices reverses products. -/
protected theorem transpose_mul (U V : unitaryGroup n α) :
    UnitaryGroup.transpose (U * V) = UnitaryGroup.transpose V * UnitaryGroup.transpose U :=
  Subtype.ext <| by
    simp only [transpose_coe, Submonoid.coe_mul, Matrix.transpose_mul]

/-- Transposition of unitary matrices is an involution. -/
@[simp]
protected theorem transpose_transpose (U : unitaryGroup n α) :
    UnitaryGroup.transpose (UnitaryGroup.transpose U) = U :=
  Subtype.ext <| by simp only [transpose_coe, Matrix.transpose_transpose]

/-- Transposition of unitary matrices is continuous. -/
theorem continuous_transpose [TopologicalSpace α] :
    Continuous (UnitaryGroup.transpose : unitaryGroup n α → unitaryGroup n α) :=
  Continuous.subtype_mk continuous_subtypeVal.matrix_transpose _

end Algebra

/-- The transpose of a unitary matrix `U` acts on Euclidean space by
`⟪x, Uᵀ y⟫ = ⟪conj y, U (conj x)⟫`, where `conj` is conjugation of the coordinates. -/
theorem inner_transpose_smul {𝕜 : Type*} [RCLike 𝕜] (U : unitaryGroup n 𝕜)
    (x y : EuclideanSpace 𝕜 n) :
    ⟪x, UnitaryGroup.transpose U • y⟫_𝕜 =
      ⟪WithLp.toLp 2 (star y.ofLp), U • WithLp.toLp 2 (star x.ofLp)⟫_𝕜 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Submonoid.smul_def, WithLp.ofLp_smul,
    Matrix.smul_eq_mulVec, transpose_coe, star_star]
  rw [dotProduct_comm, dotProduct_transpose_mulVec, dotProduct_comm]

end Matrix.UnitaryGroup
