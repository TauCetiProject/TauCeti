/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive semidefinite matrices proportional to their square

A Hermitian matrix `M` with `M * M = κ • M` for some `κ ≥ 0` is `κ` times an orthogonal projection
if `κ ≠ 0`, and zero if `κ = 0`. In both cases it is positive semidefinite. This certifies the
positivity of an explicit matrix with a single nonzero eigenvalue from one matrix product.

## Main results

* `Matrix.IsHermitian.posSemidef_of_mul_self_eq_smul`: a Hermitian matrix `M` with
  `M * M = κ • M` and `κ ≥ 0` is positive semidefinite.
-/

public section

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜]

/-- A Hermitian matrix whose square is `κ` times itself, with `κ ≥ 0`, is positive semidefinite. -/
theorem IsHermitian.posSemidef_of_mul_self_eq_smul {M : Matrix n n 𝕜} (hM : M.IsHermitian) {κ : 𝕜}
    (hκ : 0 ≤ κ) (h : M * M = κ • M) : M.PosSemidef := by
  have hM' : Mᴴ * M = κ • M := by rw [hM.eq, h]
  rcases eq_or_ne κ 0 with rfl | hκ₀
  · rw [zero_smul, conjTranspose_mul_self_eq_zero] at hM'
    exact hM' ▸ .zero
  · rw [← inv_smul_smul₀ hκ₀ M, ← hM']
    have hκ' : 0 ≤ κ⁻¹ := by
      simpa [(IsSelfAdjoint.of_nonneg hκ).star_eq, hκ₀] using star_left_conjugate_nonneg hκ κ⁻¹
    exact (posSemidef_conjTranspose_mul_self _).smul hκ'

end Matrix
