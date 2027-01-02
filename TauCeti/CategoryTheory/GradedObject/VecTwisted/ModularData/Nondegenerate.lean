/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.ModularData.Basic
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.ModularData.Algebra

/-!
# Nondegeneracy of pointed modular data

This file identifies the actual categorical pointed S-matrix with the bicharacter matrix and
transfers the finite Fourier inverse, nondegeneracy criterion, and square formula to it.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.VecTwisted

variable {R G : Type u} [CommRing R] [CommGroup G] [DecidableEq G]
  (σ : GradedObject.AbelianCocycle (Additive G) R)

section PointedSMatrix

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommGroup H] [DecidableEq H] [Fintype H]
  (τ : GradedObject.AbelianCocycle (Additive H) k)

omit [CharZero k] [Fintype H] in
/-- The categorical pointed S-matrix is exactly the bicharacter matrix. -/
theorem pointedSMatrix_eq_bicharacterMatrix [Finite H] :
    pointedSMatrix τ = bicharacterMatrix τ := by
  ext g h
  rw [pointedSMatrix_apply, bicharacterMatrix_apply, scalarBicharacter_apply]

omit [IsAlgClosed k] [CharZero k] [Fintype H] in
/-- The categorical charge-conjugation matrix is the inverse-degree permutation matrix. -/
theorem pointedDualMatrix_eq_gradingDualMatrix :
    pointedDualMatrix τ = (gradingDualMatrix : Matrix H H k) := by
  ext g h
  rw [pointedDualMatrix_apply, gradingDualMatrix_apply]

/-- The pointed S-matrix is invertible exactly when the double-braiding bicharacter is
nondegenerate. -/
theorem isUnit_pointedSMatrix_iff :
    IsUnit (pointedSMatrix τ) ↔ BicharacterNondegenerate τ := by
  rw [pointedSMatrix_eq_bicharacterMatrix, isUnit_bicharacterMatrix_iff]

/-- Under nondegeneracy, the displayed Fourier matrix is the inverse of the categorical
pointed S-matrix. -/
theorem inv_pointedSMatrix (hτ : BicharacterNondegenerate τ) :
    (pointedSMatrix τ)⁻¹ = bicharacterMatrixInv τ := by
  rw [pointedSMatrix_eq_bicharacterMatrix]
  exact Matrix.inv_eq_left_inv (bicharacterMatrix_inv_mul τ hτ)

omit [CharZero k] in
/-- The categorical pointed S-matrix satisfies `S² = |H| E`. -/
theorem pointedSMatrix_sq (hτ : BicharacterNondegenerate τ) :
    pointedSMatrix τ * pointedSMatrix τ =
      (Fintype.card H : k) • pointedDualMatrix τ := by
  rw [pointedSMatrix_eq_bicharacterMatrix,
    pointedDualMatrix_eq_gradingDualMatrix]
  exact bicharacterMatrix_sq τ hτ

end PointedSMatrix

end TauCeti.VecTwisted
