/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.NoncompactPart

/-!
# Products of principal minors of elements of an indefinite unitary group

Let `ε : ι → ℤˣ` be signs and `J = diagonal ε`. If `gᴴ * J * g = J`, then `g⁻¹ = J * gᴴ * J`, so
the products of principal minors of `g⁻¹` are the conjugates of those of `g`.

## Main results

* `Matrix.principalMinorProd_inv_of_conjTranspose_mul_diagonal_mul_eq`: `m_w(g⁻¹)` is the conjugate
  of `m_w(g)` when `g` preserves the form of signs `ε`.

## Provenance

* `Matrix.principalMinorProd_inv_of_conjTranspose_mul_diagonal_mul_eq` is adapted from
  `New.weightMinors_unitary_inv` in `src/Lib/DiscreteSeries/FlenstedJensen/PsiKTypes.lean` of
  <https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC; descended from <https://github.com/lsernau/grh-lean>), stated there
  over `ℂ`.
-/

public section

namespace Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [StarRing K] {ε : ι → ℤˣ}

/-- If `g` preserves the form of signs `ε`, then the product of principal minors of weight `w` of
`g⁻¹` is the conjugate of that of `g`. -/
theorem principalMinorProd_inv_of_conjTranspose_mul_diagonal_mul_eq {g : Matrix ι ι K}
    (h : gᴴ * diagonal (fun i ↦ (ε i : K)) * g = diagonal (fun i ↦ (ε i : K))) (w : ι → ℤ) :
    g⁻¹.principalMinorProd w = star (g.principalMinorProd w) := by
  rw [inv_eq_left_inv (diagonal_mul_conjTranspose_mul_diagonal_mul_self ε h),
    ← principalMinorProd_conjTranspose, principalMinorProd_def, principalMinorProd_def]
  simp only [← principalMinor_univ, principalMinor_diagonal_mul_mul_diagonal]

end Matrix
