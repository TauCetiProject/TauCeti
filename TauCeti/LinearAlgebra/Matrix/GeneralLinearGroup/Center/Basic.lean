/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# The centre of `GL n R`

The centre of `GL n R` consists of the scalar matrices with unit entry, which is Mathlib's
`Matrix.GeneralLinearGroup.center_eq_range_scalar`. Read on column vectors, an invertible matrix is
central exactly when it multiplies every vector by one unit scalar. This is the form in which the
kernel of an action of `GL n R` through its action on `n → R` is identified with the centre.

The product of an entry of `g` and an entry of `g⁻¹` does not change when `g` is multiplied by a
central matrix, so it is a function on `GL n R` modulo its centre.

## Main results

* `Matrix.GeneralLinearGroup.mem_center_iff_exists_forall_mulVec_eq_smul`: an invertible matrix
  is central exactly when it acts on `n → R` as a unit scalar.
* `Matrix.GeneralLinearGroup.mul_apply_mul_inv_apply_of_mem_center`: the products of an entry of `g`
  and an entry of `g⁻¹` are invariant under multiplication of `g` by central matrices.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **An invertible matrix is central exactly when it acts on column vectors as a unit scalar.** -/
theorem mem_center_iff_exists_forall_mulVec_eq_smul {g : GL n R} :
    g ∈ Subgroup.center (GL n R) ↔ ∃ u : Rˣ, ∀ v : n → R, (g : Matrix n n R) *ᵥ v = u • v := by
  rw [center_eq_range_scalar]
  refine exists_congr fun u ↦ ⟨fun h v ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    simp [scalar, Units.smul_def]
  · ext i j
    have := congrFun (h (Pi.single j 1)) i
    simp only [mulVec_single_one, Pi.smul_apply, col_apply] at this
    rw [this]
    simp [scalar, scalar_apply, diagonal_apply, Pi.single_apply, Units.smul_def]

/-- The product of an entry of `g` and an entry of `g⁻¹` does not change when `g` is multiplied by
a central matrix. -/
theorem mul_apply_mul_inv_apply_of_mem_center (g : GL n R) {z : GL n R}
    (hz : z ∈ Subgroup.center (GL n R)) (i k l j : n) :
    (g * z) i k * (g * z)⁻¹ l j = g i k * g⁻¹ l j := by
  rw [center_eq_range_scalar] at hz
  obtain ⟨r, rfl⟩ := hz
  rw [_root_.mul_inv_rev, ← map_inv]
  simp only [Units.val_mul, coe_scalar, scalar_apply, mul_diagonal, diagonal_mul]
  rw [mul_assoc, Units.mul_inv_cancel_left]

end Matrix.GeneralLinearGroup
