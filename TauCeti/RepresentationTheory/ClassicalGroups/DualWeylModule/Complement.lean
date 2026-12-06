/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Tensor

import Mathlib.Data.Matrix.PEquiv

/-!
# Complementary column tensors

Complementing the row set in each column gives a signed permutation between the tensor bases
of diagrams with complementary column heights. The signs make the permutation an integral
isometry and turn the compound action of a matrix into the action of its inverse transpose,
with one determinant factor per column. This is the tensor duality used to construct pairings
of complementary Weyl lattices.

This construction is the tensor step of `New.GL.exists_star_matrix` in `Lib/GLn/Dual.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at
`72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open Matrix

namespace TauCeti

variable {N : ℕ} {μ ν : YoungDiagram}

namespace ColumnStrictFilling

/-- Complement the row set in each column, reordering columns according to `e`. The heights
of corresponding columns must add to the number of available rows. -/
noncomputable def complEquiv (e : Fin (μ.rowLen 0) ≃ Fin (ν.rowLen 0))
    (h : ∀ j, ν.colLen (e j) + μ.colLen j = N) :
    ColumnStrictFilling N μ ≃ ColumnStrictFilling N ν :=
  e.piCongr fun j ↦ Set.powersetCard.compl (by simpa using h j)

/-- At the corresponding column, the new row set is the complement of the original set. -/
@[simp] theorem complEquiv_apply_apply (e : Fin (μ.rowLen 0) ≃ Fin (ν.rowLen 0))
    (h : ∀ j, ν.colLen (e j) + μ.colLen j = N) (S : ColumnStrictFilling N μ)
    (j : Fin (μ.rowLen 0)) :
    complEquiv e h S (e j) = Set.powersetCard.compl (by simpa using h j) (S j) := by
  exact Equiv.piCongr_apply_apply e _ S j

/-- The product of the shuffle signs of the columns, each listing the chosen rows before
their complement. -/
noncomputable def sign (S : ColumnStrictFilling N μ) : ℤˣ :=
  ∏ j, Set.powersetCard.sign (S j)

/-- The shuffle sign of a filling is the product of its individual column signs. -/
theorem sign_eq_prod (S : ColumnStrictFilling N μ) :
    S.sign = ∏ j, Set.powersetCard.sign (S j) := (rfl)

end ColumnStrictFilling

namespace DualWeylModule

variable {R : Type*} [CommRing R]
variable (e : Fin (μ.rowLen 0) ≃ Fin (ν.rowLen 0)) (h : ∀ j, ν.colLen (e j) + μ.colLen j = N)

/-- The signed complement matrix sends the tensor of `S` to the tensor of its complementary
filling multiplied by the product of the column shuffle signs. Its natural coefficient ring is
`ℤ`, and the same formula works over any commutative ring. -/
noncomputable def tensorComplement : Matrix (ColumnStrictFilling N ν) (ColumnStrictFilling N μ) R :=
  open Classical in
  (ColumnStrictFilling.complEquiv e h).symm.toPEquiv.toMatrix *
    diagonal (fun S ↦ ((S.sign : ℤ) : R))

/-- The unique possibly nonzero entry in a column of the signed complement matrix is at the
complementary filling. -/
theorem tensorComplement_apply (U : ColumnStrictFilling N ν) (S : ColumnStrictFilling N μ) :
    tensorComplement (R := R) e h U S = open Classical in
      if ColumnStrictFilling.complEquiv e h S = U then ((S.sign : ℤ) : R) else 0 := by
  classical
  simp only [tensorComplement, mul_diagonal, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Equiv.symm_apply_eq, ite_mul, one_mul, zero_mul]
  exact if_congr eq_comm rfl rfl

/-- The coordinate at the complement of `S` is the coordinate at `S` times its shuffle sign. -/
@[simp] theorem tensorComplement_mulVec_apply (v : ColumnStrictFilling N μ → R)
    (S : ColumnStrictFilling N μ) :
    (tensorComplement e h *ᵥ v) (ColumnStrictFilling.complEquiv e h S) =
      ((S.sign : ℤ) : R) * v S := by
  classical
  simp [mulVec, dotProduct, tensorComplement_apply]

/-- The signed complement matrix commutes with change of coefficients. -/
theorem tensorComplement_map {R' : Type*} [CommRing R'] (φ : R →+* R') :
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
    · simp [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    · simp [hST, hST.symm]
  · intro U _ hU
    simp [tensorComplement_apply, Ne.symm hU]
  · simp

/-- The signed complement matrix has its transpose as its inverse on the target. -/
@[simp] theorem tensorComplement_mul_transpose_tensorComplement
    [DecidableEq (ColumnStrictFilling N ν)] :
    tensorComplement (R := R) e h * (tensorComplement (R := R) e h)ᵀ = 1 := by
  classical
  exact (Matrix.mul_eq_one_comm_of_equiv (ColumnStrictFilling.complEquiv e h)).mp
    (transpose_tensorComplement_mul_tensorComplement e h)

/-- In the complementary tensor bases, the action of `A` corresponds to the action of its
inverse transpose `B`, multiplied by one copy of `det A` per column. -/
theorem tensorComplement_mul_tensorCompound (A B : Matrix (Fin N) (Fin N) R)
    (hAB : A * Bᵀ = 1) :
    tensorComplement e h * tensorCompound μ A =
      A.det ^ μ.rowLen 0 • (tensorCompound ν B * tensorComplement e h) := by
  classical
  let E := ColumnStrictFilling.complEquiv e h
  have hentry (S T : ColumnStrictFilling N μ) :
      tensorCompound μ A S T =
        ((S.sign : ℤ) : R) * ((T.sign : ℤ) : R) *
          (A.det ^ μ.rowLen 0 * tensorCompound ν B (E S) (E T)) := by
    have hp : (∏ _ : Fin (μ.rowLen 0), A.det) = A.det ^ μ.rowLen 0 := by simp
    rw [tensorCompound_apply, tensorCompound_apply, ← e.prod_comp, ← hp]
    simp only [E, ColumnStrictFilling.complEquiv_apply_apply, ColumnStrictFilling.sign_eq_prod,
      Units.coe_prod, Int.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [A.compound_eq_sign_smul_det_mul_compound_compl B hAB (by simpa using h j)]
    simp [Units.smul_def]
  ext U T
  obtain ⟨S, rfl⟩ := E.surjective U
  have hS : ((S.sign : ℤ) : R) * ((S.sign : ℤ) : R) = 1 := by
    simp [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp only [Matrix.smul_apply, Matrix.mul_apply, tensorComplement_apply, E,
    (ColumnStrictFilling.complEquiv e h).injective.eq_iff, ite_mul, mul_ite, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_eq_mul]
  rw [hentry]
  linear_combination ((T.sign : ℤ) : R) *
    (A.det ^ μ.rowLen 0 * tensorCompound ν B (E S) (E T)) * hS

end DualWeylModule

end TauCeti
