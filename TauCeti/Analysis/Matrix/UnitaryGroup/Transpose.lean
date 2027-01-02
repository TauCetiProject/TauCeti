/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.EuclideanLin.Transpose

/-!
# Transposition on the unitary group

The transpose `Uᵀ` of a unitary matrix `U` is unitary (`Matrix.UnitaryGroup.transpose`), and
`U ↦ Uᵀ` is a continuous involutive anti-automorphism of the unitary group. On Euclidean space over
`ℝ` or `ℂ`, transposition exchanges the two arguments of the inner product up to entrywise
conjugation: `⟪x, Uᵀ y⟫ = ⟪conj y, U (conj x)⟫`.

## Main results

* `Matrix.UnitaryGroup.inner_transpose_smul`: `⟪x, Uᵀ y⟫ = ⟪conj y, U (conj x)⟫`.
-/

public section

open scoped InnerProductSpace

namespace Matrix

namespace UnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The transpose of a unitary matrix `U` acts on Euclidean space by
`⟪x, Uᵀ y⟫ = ⟪conj y, U (conj x)⟫`, where `conj` is conjugation of the coordinates. -/
theorem inner_transpose_smul {𝕜 : Type*} [RCLike 𝕜] (U : unitaryGroup n 𝕜)
    (x y : EuclideanSpace 𝕜 n) :
    ⟪x, UnitaryGroup.transpose U • y⟫_𝕜 =
      ⟪WithLp.toLp 2 (star y.ofLp), U • WithLp.toLp 2 (star x.ofLp)⟫_𝕜 := by
  simpa only [Submonoid.smul_def, transpose_coe, toLpLin_apply, ← Matrix.smul_eq_mulVec,
    WithLp.toLp_smul, WithLp.toLp_ofLp] using inner_transpose_toEuclideanLin U.val x y

end UnitaryGroup

end Matrix
