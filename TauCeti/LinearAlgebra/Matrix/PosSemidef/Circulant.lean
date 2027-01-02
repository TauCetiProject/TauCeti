/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.PosSemidef.ScaledIdempotent

/-!
# Positive semidefinite circulant matrices

A circulant matrix `M` is determined by its first column `v`, and the first column of `M * M` is
`M *ᵥ v`. So a Hermitian circulant matrix satisfies `M * M = κ • M` as soon as `M *ᵥ v = κ • v`, and
then for `κ ≥ 0` it is positive semidefinite
(`Matrix.IsHermitian.posSemidef_of_mul_self_eq_smul`). This certifies the positivity of an explicit
circulant matrix with a single nonzero eigenvalue from one matrix-vector product.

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
  have hstar : star (fun i ↦ v (-i)) = v := by
    ext i
    rw [Pi.star_apply, hv]
  have hM : (circulant v).IsHermitian := by rw [IsHermitian, conjTranspose_circulant, hstar]
  exact hM.posSemidef_of_mul_self_eq_smul hκ (by rw [circulant_mul, h, circulant_smul])

end Matrix
