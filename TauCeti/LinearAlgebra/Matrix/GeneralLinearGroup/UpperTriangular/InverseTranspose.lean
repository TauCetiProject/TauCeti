/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# Inverse transpose and triangular invertible matrices

Inverse transpose exchanges upper and lower triangular invertible matrices and inverts
their diagonal units.
-/

public section

open Matrix

namespace TauCeti.UpperTriangularGroup

/-- The inverse transpose of an invertible upper triangular matrix is lower triangular. -/
theorem isLowerTriangular_inverseTranspose {A n : Type*} [CommRing A] [Fintype n]
    [LinearOrder n] (β : upperTriangularGroup n A) :
    (GeneralLinearGroup.inverseTranspose (β : GL n A)).val.IsLowerTriangular := by
  rw [GeneralLinearGroup.coe_inverseTranspose]
  exact (UpperTriangularGroup.isUpperTriangular β⁻¹).transpose

/-- An invertible lower triangular matrix with diagonal `t` is the inverse transpose of an
invertible upper triangular matrix with diagonal `t⁻¹`. -/
theorem _root_.Matrix.GeneralLinearGroup.exists_upperTriangular_inverseTranspose_eq
    {A n : Type*} [CommRing A] [Fintype n] [LinearOrder n] {b : GL n A} {t : n → Aˣ}
    (hb : b.val.IsLowerTriangular) (ht : ∀ i, (t i : A) = b i i) :
    ∃ β : upperTriangularGroup n A,
      GeneralLinearGroup.inverseTranspose (β : GL n A) = b ∧
        UpperTriangularGroup.diag β = t⁻¹ := by
  let γ : upperTriangularGroup n A := ⟨GeneralLinearGroup.inverseTranspose b⁻¹,
    UpperTriangularGroup.mem_iff.mpr (by
      rw [GeneralLinearGroup.coe_inverseTranspose, inv_inv]; exact hb.transpose)⟩
  refine ⟨γ⁻¹, by simp [γ, -GeneralLinearGroup.coe_inverseTranspose], ?_⟩
  rw [map_inv, _root_.inv_inj]
  funext i
  ext
  rw [UpperTriangularGroup.diag_apply_val, ht, GeneralLinearGroup.coe_inverseTranspose, inv_inv,
    transpose_apply]

end TauCeti.UpperTriangularGroup
