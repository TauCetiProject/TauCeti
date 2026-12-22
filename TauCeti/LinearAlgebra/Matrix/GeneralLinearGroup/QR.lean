/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

import TauCeti.Analysis.InnerProductSpace.GramSchmidt.BlockTriangular

/-!
# The weighted block-triangular `QR` factorization of an invertible matrix

Every invertible matrix `g : GL ι 𝕜` over `ℝ` or `ℂ` factors as `g = U b` with `U` unitary and `b`
in the block upper-triangular subgroup `TauCeti.blockTriangularGroup 𝕜 wt` for any weight
`wt : ι → α` into a linear order `α`. Taking `wt = id` recovers the classical upper-triangular `QR`
factorization `g = U b` with `b ∈ upperTriangularGroup ι 𝕜`.

The proof applies weighted block-triangular Gram–Schmidt orthonormalization
(`Matrix.exists_blockTriangular_conjTranspose_mul_self_eq_one_of_injective`) to `g` to obtain
`P : GL ι 𝕜` block upper triangular for `wt` with `(g * P)ᴴ * (g * P) = 1`; then `U = g * P` is
unitary and `b = U⁻¹ * g = P⁻¹` lies in `blockTriangularGroup 𝕜 wt`.

## Main results

* `Matrix.GeneralLinearGroup.exists_mem_blockTriangularGroup_toUnits_mul_eq`: every invertible
  matrix over `ℝ` or `ℂ` is a unitary matrix times an element of
  `TauCeti.blockTriangularGroup 𝕜 wt`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press,
  2013, Section 2.1 (the `QR` factorization).
-/

public section

open Matrix TauCeti

namespace Matrix.GeneralLinearGroup

variable {ι α 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α] [RCLike 𝕜]

/-- **Weighted block-triangular `QR` factorization:** every invertible matrix `g : GL ι 𝕜` over `ℝ`
or `ℂ` factors as `Unitary.toUnits U * b = g` with `U : unitaryGroup ι 𝕜` and
`b ∈ TauCeti.blockTriangularGroup 𝕜 wt`. -/
theorem exists_mem_blockTriangularGroup_toUnits_mul_eq (g : GL ι 𝕜) (wt : ι → α) :
    ∃ U : unitaryGroup ι 𝕜, ∃ b ∈ blockTriangularGroup 𝕜 wt, Unitary.toUnits U * b = g := by
  obtain ⟨P, hP_tri, hP_orth⟩ :=
    Matrix.exists_blockTriangular_conjTranspose_mul_self_eq_one_of_injective wt
      (mulVec_injective_of_isUnit g.isUnit)
  have hU : (g : Matrix ι ι 𝕜) * P ∈ unitaryGroup ι 𝕜 :=
    Matrix.mem_unitaryGroup_iff'.mpr (by simpa only [Matrix.star_eq_conjTranspose] using hP_orth)
  set U : unitaryGroup ι 𝕜 := ⟨_, hU⟩
  have hinv : (Unitary.toUnits U)⁻¹ * g = P⁻¹ := by
    have hmul : (Unitary.toUnits U : GL ι 𝕜) = g * P :=
      Units.ext (Unitary.val_toUnits_apply U)
    rw [hmul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hB : (Unitary.toUnits U)⁻¹ * g ∈ blockTriangularGroup 𝕜 wt := by
    rw [hinv]
    exact (blockTriangularGroup 𝕜 wt).inv_mem (mem_blockTriangularGroup_iff.mpr hP_tri)
  exact ⟨U, _, hB, mul_inv_cancel_left _ _⟩

end Matrix.GeneralLinearGroup
