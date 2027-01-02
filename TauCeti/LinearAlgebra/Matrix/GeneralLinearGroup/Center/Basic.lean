/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# The centre of `GL n R`

The centre of `GL n R` consists of the scalar matrices with unit entry, which is Mathlib's
`Matrix.GeneralLinearGroup.center_eq_range_scalar`. Read on column vectors, an invertible matrix is
central exactly when it multiplies every vector by one unit scalar. This is the form in which the
kernel of an action of `GL n R` through its action on `n → R` is identified with the centre.

The product of an entry of `g` and an entry of `g⁻¹` does not change when `g` is multiplied by a
central matrix, so it is a function on `GL n R` modulo its centre. These functions separate the
points of this quotient.

For nonempty `n` the scalar matrix determines its entry, so the centre is isomorphic to `Rˣ`.

## Main definitions

* `Matrix.GeneralLinearGroup.scalarEquivCenter`: the isomorphism `u ↦ scalar n u` of `Rˣ` with the
  centre of `GL n R`, for nonempty `n`.

## Main results

* `Matrix.GeneralLinearGroup.mem_center_iff_exists_forall_mulVec_eq_smul`: an invertible matrix
  is central exactly when it acts on `n → R` as a unit scalar.
* `Matrix.GeneralLinearGroup.mul_apply_mul_inv_apply_of_mem_center`: the products of an entry of `g`
  and an entry of `g⁻¹` are invariant under multiplication of `g` by central matrices.
* `Matrix.GeneralLinearGroup.inv_mul_mem_center_of_forall_apply_mul_inv_apply_eq`: conversely, two
  matrices for which all these products agree differ by a central matrix.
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

/-- If all products of an entry of `g` and an entry of `g⁻¹` agree with those for `h`, then `g` and
`h` differ by a central matrix. The products are the entries of the matrices of `x ↦ g x g⁻¹`. -/
theorem inv_mul_mem_center_of_forall_apply_mul_inv_apply_eq {g h : GL n R}
    (H : ∀ a i j b, g.val a i * (g⁻¹).val j b = h.val a i * (h⁻¹).val j b) :
    g⁻¹ * h ∈ Subgroup.center (GL n R) := by
  rw [mem_center_iff_val_mem_range_scalar, mem_range_scalar_iff_commute_single']
  intro i j
  have h1 : g.val * single i j 1 * (g⁻¹).val = h.val * single i j 1 * (h⁻¹).val := by
    ext a b
    simpa [Matrix.mul_apply, Matrix.single_apply, ite_and] using H a i j b
  have h2 := congr((g⁻¹).val * $h1 * h.val)
  simpa [mul_assoc, commute_iff_eq, SemiconjBy] using h2

section Nonempty

variable [Nonempty n]

variable (n R) in
/-- For nonempty `n`, the isomorphism of `Rˣ` with the centre of `GL n R` that sends a unit to the
scalar matrix with this entry. -/
noncomputable def scalarEquivCenter : Rˣ ≃* Subgroup.center (GL n R) :=
  (MonoidHom.ofInjective scalar_injective).trans
    (MulEquiv.subgroupCongr center_eq_range_scalar.symm)

@[simp]
theorem coe_scalarEquivCenter_apply (u : Rˣ) :
    (scalarEquivCenter n R u : GL n R) = scalar n u :=
  (rfl)

/-- The unit attached to a scalar matrix is its entry. -/
@[simp]
theorem scalarEquivCenter_symm_scalar (u : Rˣ) (h : scalar n u ∈ Subgroup.center (GL n R)) :
    (scalarEquivCenter n R).symm ⟨scalar n u, h⟩ = u :=
  (scalarEquivCenter n R).symm_apply_eq.2 (Subtype.ext (coe_scalarEquivCenter_apply u).symm)

/-- A central matrix is the scalar matrix of the unit attached to it. -/
@[simp]
theorem scalar_scalarEquivCenter_symm (z : Subgroup.center (GL n R)) :
    scalar n ((scalarEquivCenter n R).symm z) = (z : GL n R) := by
  rw [← coe_scalarEquivCenter_apply, MulEquiv.apply_symm_apply]

/-- The unit attached to a central matrix `z` is the unit `u` with `z = scalar n u`. -/
theorem scalarEquivCenter_symm_apply_eq_iff {z : Subgroup.center (GL n R)} {u : Rˣ} :
    (scalarEquivCenter n R).symm z = u ↔ (z : GL n R) = scalar n u := by
  rw [MulEquiv.symm_apply_eq, Subtype.ext_iff, coe_scalarEquivCenter_apply]

end Nonempty

end Matrix.GeneralLinearGroup
