/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.PosSemidef.Basic
import Mathlib.Algebra.Order.Star.Int
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Gram.Spanning
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Positive semidefiniteness of integral matrices under scalar extension

A spanning Gram factorization reduces preservation of positive semidefiniteness to the
corresponding result for positive definite integral matrices.
-/

public section

namespace Matrix

variable {K : Type*} [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K]

/-- An integral matrix is positive semidefinite exactly when its scalar extension to a
star-ordered field is. In particular, a real Gram matrix with integral entries gives an
integral positive semidefinite form. -/
@[simp]
theorem posSemidef_map_intCast_iff {I : Type*} {A : Matrix I I ℤ} :
    (A.map (Int.cast : ℤ → K)).PosSemidef ↔ A.PosSemidef := by
  classical
  have hstar : Function.Semiconj (Int.castRingHom K) star star := fun x ↦ by simp
  refine ⟨fun h ↦ PosSemidef.of_map (f := Int.castRingHom K) h
    Int.cast_le.mp hstar, fun h ↦ ?_⟩
  refine posSemidef_iff_submatrix_finset.mpr fun s ↦ ?_
  obtain ⟨B, F, hB, hM, -⟩ :=
    (h.submatrix (Subtype.val : s → I)).exists_posDef_eq_conjTranspose_mul_mul
  rw [submatrix_map, hM, ← Int.coe_castRingHom,
    ← conjTranspose_map_mul_mul (f := Int.castRingHom K) hstar]
  exact (posDef_map_intCast_iff.mpr hB).posSemidef.conjTranspose_mul_mul_same _

end Matrix
