/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Tensor.Basic

import Mathlib.Data.Matrix.PEquiv
import TauCeti.Algebra.Ring.Int.Units

/-!
# Complementary column tensors

Complementing the row set in each column gives a signed permutation between the tensor bases
of diagrams along any matching of columns with complementary heights. The signs make the
permutation an integral isometry and turn the compound action of a matrix into the action of
its inverse transpose, with one determinant factor per column. The normalized specialization to
column reversal is used to construct pairings of complementary Weyl lattices.

## Main results

* `TauCeti.DualWeylModule.tensorComplement`: the signed permutation matrix.
* `TauCeti.DualWeylModule.sign_mul_tensorCompound_complEquiv_apply`: Jacobi's identity on
  tensor entries at complementary fillings.
* `TauCeti.DualWeylModule.tensorComplement_mul_tensorCompound`: the intertwining identity for
  the signed permutation matrix.

This construction is the tensor step of `New.GL.exists_star_matrix` in `Lib/GLn/Dual.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at
`72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open Matrix

namespace TauCeti

variable {N : ℕ} {μ ν : YoungDiagram}

namespace DualWeylModule

variable (e : Fin (μ.rowLen 0) ≃ Fin (ν.rowLen 0)) (h : ∀ j, ν.colLen (e j) + μ.colLen j = N)

section Ring

variable {R : Type*} [Ring R]

/-- The signed complement matrix sends the tensor of `S` to the tensor of its complementary
filling multiplied by the product of the column shuffle signs. Its natural coefficient ring is
`ℤ`, and the same formula works over any ring. -/
noncomputable def tensorComplement : Matrix (ColumnStrictFilling N ν) (ColumnStrictFilling N μ) R :=
  open Classical in
  (ColumnStrictFilling.complEquiv e h).symm.toPEquiv.toMatrix *
    diagonal (fun S ↦ ((S.sign : ℤ) : R))

/-- The unique possibly nonzero entry in a column of the signed complement matrix is at the
complementary filling. -/
theorem tensorComplement_apply [DecidableEq (ColumnStrictFilling N ν)]
    (U : ColumnStrictFilling N ν) (S : ColumnStrictFilling N μ) :
    tensorComplement (R := R) e h U S =
      if ColumnStrictFilling.complEquiv e h S = U then ((S.sign : ℤ) : R) else 0 := by
  classical
  simp only [tensorComplement, mul_diagonal, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Equiv.symm_apply_eq, ite_mul, one_mul, zero_mul]
  by_cases hSU : ColumnStrictFilling.complEquiv e h S = U
  · rw [ite_eq_left hSU, ite_eq_left hSU.symm]
  · rw [ite_eq_right hSU, ite_eq_right (Ne.symm hSU)]

/-- The coordinate at the complement of `S` is the coordinate at `S` times its shuffle sign. -/
@[simp] theorem tensorComplement_mulVec_apply (v : ColumnStrictFilling N μ → R)
    (S : ColumnStrictFilling N μ) :
    (tensorComplement e h *ᵥ v) (ColumnStrictFilling.complEquiv e h S) =
      ((S.sign : ℤ) : R) * v S := by
  classical
  simp [mulVec, dotProduct, tensorComplement_apply]

/-- The signed complement matrix commutes with change of coefficients. -/
theorem tensorComplement_map {R' : Type*} [Ring R'] (φ : R →+* R') :
    (tensorComplement e h).map φ = tensorComplement e h := by
  classical
  ext U S
  simp only [Matrix.map_apply, tensorComplement_apply]
  split_ifs <;> simp

/-- The signed complement matrix has its transpose as its inverse on the source. In particular
it preserves the integral dot product of the column tensors. -/
@[simp] theorem transpose_tensorComplement_mul_tensorComplement
    [DecidableEq (ColumnStrictFilling N μ)] :
    (tensorComplement (R := R) e h)ᵀ * tensorComplement (R := R) e h = 1 := by
  classical
  ext S T
  rw [Matrix.mul_apply, Finset.sum_eq_single (ColumnStrictFilling.complEquiv e h S)]
  · simp only [transpose_apply, tensorComplement_apply, ↓reduceIte,
      (ColumnStrictFilling.complEquiv e h).injective.eq_iff, Matrix.one_apply]
    rcases eq_or_ne S T with rfl | hST
    · simpa using Int.cast_units_mul_self (R := R) S.sign
    · simp [hST, hST.symm]
  · intro U _ hU
    simp [tensorComplement_apply, Ne.symm hU]
  · simp

/-- The signed complement matrix has its transpose as its inverse on the target. -/
@[simp] theorem tensorComplement_mul_transpose_tensorComplement
    [DecidableEq (ColumnStrictFilling N ν)] :
    tensorComplement (R := R) e h * (tensorComplement (R := R) e h)ᵀ = 1 := by
  classical
  let E := ColumnStrictFilling.complEquiv e h
  ext U V
  obtain ⟨S, rfl⟩ := E.surjective U
  simp only [Matrix.mul_apply, transpose_apply, tensorComplement_apply, E, Equiv.apply_eq_iff_eq,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply]
  by_cases hSV : E S = V
  · simp [E, hSV, Int.cast_units_mul_self]
  · simp [E, hSV]

end Ring

variable {R : Type*} [CommRing R]

/-- The entry at two complementary fillings, multiplied by the original column signs, equals
the original entry for the inverse transpose, with one determinant factor per column. -/
theorem sign_mul_tensorCompound_complEquiv_apply (A B : Matrix (Fin N) (Fin N) R)
    (hAB : A * Bᵀ = 1) (S T : ColumnStrictFilling N μ) :
    ((S.sign : ℤ) : R) * ((T.sign : ℤ) : R) *
        tensorCompound ν A (ColumnStrictFilling.complEquiv e h S)
          (ColumnStrictFilling.complEquiv e h T) =
      A.det ^ μ.rowLen 0 * tensorCompound μ B S T := by
  have hB : A⁻¹ᵀ = B := by rw [Matrix.inv_eq_right_inv hAB, Matrix.transpose_transpose]
  have hp : (∏ _ : Fin (μ.rowLen 0), A.det) = A.det ^ μ.rowLen 0 := by simp
  rw [tensorCompound_apply, tensorCompound_apply, ← e.prod_comp, ← hp]
  simp only [ColumnStrictFilling.complEquiv_apply_apply, ColumnStrictFilling.sign_eq_prod,
    Units.coe_prod, Int.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simpa [Units.smul_def, zsmul_eq_mul, hB] using
    Matrix.compound_compl_eq_det_mul_compound_inv_transpose (by simpa using h j)
      (Matrix.isUnit_det_of_right_inverse hAB) (S j) (T j)

/-- In the complementary tensor bases, the action of `A` corresponds to the action of its
inverse transpose `B`, multiplied by one copy of `det A` per column. -/
theorem tensorComplement_mul_tensorCompound (A B : Matrix (Fin N) (Fin N) R)
    (hAB : A * Bᵀ = 1) :
    tensorComplement e h * tensorCompound μ A =
      A.det ^ μ.rowLen 0 • (tensorCompound ν B * tensorComplement e h) := by
  classical
  let E := ColumnStrictFilling.complEquiv e h
  ext U T
  obtain ⟨S, rfl⟩ := E.surjective U
  have hBA : B * Aᵀ = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hAB
  have hdet : A.det * B.det = 1 := by
    simpa [Matrix.det_mul] using congrArg Matrix.det hAB
  have hentry : tensorCompound μ A S T = A.det ^ μ.rowLen 0 *
      (((S.sign : ℤ) : R) * ((T.sign : ℤ) : R) * tensorCompound ν B (E S) (E T)) := by
    rw [sign_mul_tensorCompound_complEquiv_apply e h B A hBA S T, ← mul_assoc, ← mul_pow,
      hdet, one_pow, one_mul]
  simp only [Matrix.smul_apply, Matrix.mul_apply, tensorComplement_apply, E,
    (ColumnStrictFilling.complEquiv e h).injective.eq_iff, ite_mul, mul_ite, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_eq_mul]
  rw [hentry]
  linear_combination ((T.sign : ℤ) : R) *
    (A.det ^ μ.rowLen 0 * tensorCompound ν B (E S) (E T)) *
      Int.cast_units_mul_self (R := R) S.sign

end DualWeylModule

end TauCeti
