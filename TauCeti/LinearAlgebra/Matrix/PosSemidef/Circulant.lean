/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive semidefinite circulant matrices

A circulant matrix `M` is determined by its first column `v`, and the first column of `M * M` is
`M *ᵥ v`. So a Hermitian circulant matrix satisfies `M * M = κ • M` as soon as `M *ᵥ v = κ • v`, and
then for `κ ≥ 0` it is positive semidefinite. This certifies the positivity of an explicit circulant
matrix with a single nonzero eigenvalue from one matrix-vector product.

## Main results

* `Matrix.posSemidef_circulant_of_mulVec_eq_smul`: a Hermitian circulant matrix whose first column
  is an eigenvector for an eigenvalue `κ ≥ 0` is positive semidefinite.
-/

public section

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [AddGroup n] [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
  [StarOrderedRing 𝕜]

/-- A Hermitian circulant matrix whose first column `v` is an eigenvector for an eigenvalue `κ ≥ 0`
is positive semidefinite, since its square is `κ` times itself. -/
theorem posSemidef_circulant_of_mulVec_eq_smul {v : n → 𝕜} (hv : ∀ i, star (v (-i)) = v i) {κ : 𝕜}
    (hκ : 0 ≤ κ) (h : circulant v *ᵥ v = κ • v) : (circulant v).PosSemidef := by
  have hM : (circulant v)ᴴ * circulant v = κ • circulant v := by
    rw [conjTranspose_circulant, show star (fun i ↦ v (-i)) = v from funext hv, circulant_mul, h,
      circulant_smul]
  rcases eq_or_ne κ 0 with rfl | hκ₀
  · rw [zero_smul, conjTranspose_mul_self_eq_zero] at hM
    exact hM ▸ .zero
  · rw [← inv_smul_smul₀ hκ₀ (circulant v), ← hM]
    have hκ' : 0 ≤ κ⁻¹ := by
      simpa [(IsSelfAdjoint.of_nonneg hκ).star_eq, hκ₀] using star_left_conjugate_nonneg hκ κ⁻¹
    exact (posSemidef_conjTranspose_mul_self _).smul hκ'

end Matrix
