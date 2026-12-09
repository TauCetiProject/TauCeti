/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Semidefinite bounds on the `ℓ²` operator norm

For a matrix `A` over `ℝ` or `ℂ` and a constant `c ≥ 0`, the squared `ℓ²` operator norm is at most
`c` exactly when `c • 1 - Aᴴ * A` is positive semidefinite
(`Matrix.l2_opNorm_sq_le_iff_posSemidef`). Both sides say that `‖A x‖² ≤ c ‖x‖²` for every
vector `x`. A positive semidefiniteness certificate for `c • 1 - Aᴴ * A`, such as an exact `LDLᴴ`
factorization, therefore bounds `‖A‖` by `√c` without computing a singular value.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The quadratic form `star v ⬝ᵥ v` is the real number `∑ i, ‖v i‖ ^ 2`. -/
private theorem star_dotProduct_self_eq {ι : Type*} [Fintype ι] (v : ι → 𝕜) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by
  simp [dotProduct, RCLike.conj_mul]

/-- **Semidefinite form of an `ℓ²` operator norm bound.** For `c ≥ 0`, `‖A‖ ^ 2 ≤ c` if and only
if `c • 1 - Aᴴ * A` is positive semidefinite. The hypothesis `0 ≤ c` is needed when `n` is
empty: then the right side holds for every `c`, while `‖A‖ ^ 2 = 0`. -/
theorem l2_opNorm_sq_le_iff_posSemidef (A : Matrix m n 𝕜) {c : ℝ} (hc : 0 ≤ c) :
    ‖A‖ ^ 2 ≤ c ↔ (c • (1 : Matrix n n 𝕜) - Aᴴ * A).PosSemidef := by
  rw [l2_opNorm_sq_le_iff hc, posSemidef_iff_dotProduct_mulVec,
    and_iff_right ((isHermitian_one.smul (IsSelfAdjoint.all c)).sub
      (isHermitian_conjTranspose_mul_self A))]
  refine forall_congr' fun x ↦ ?_
  have hx : star x ⬝ᵥ ((c • (1 : Matrix n n 𝕜) - Aᴴ * A) *ᵥ x) =
      ((c * ∑ j, ‖x j‖ ^ 2 - ∑ i, ‖(A *ᵥ x) i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [sub_mulVec, ← mulVec_mulVec, dotProduct_sub, dotProduct_mulVec (star x) Aᴴ,
      ← star_mulVec, star_dotProduct_self_eq]
    simp [smul_mulVec, RCLike.real_smul_eq_coe_mul, star_dotProduct_self_eq]
  rw [hx, RCLike.ofReal_nonneg, sub_nonneg]

end Matrix
