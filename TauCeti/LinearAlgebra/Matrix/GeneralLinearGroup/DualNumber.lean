/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.DualNumber
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut

/-!
# Invertible matrices over the dual numbers

Let `A` be a commutative ring and `A[ε] = A[X]/(X²)` its ring of dual numbers. Every invertible
matrix over `A[ε]` whose reduction modulo `ε` is `P` can be written uniquely as `(1 + εQ) P` for a
matrix `Q` over `A`. This file sets up this description of `GL n A[ε]`.

## Main definitions

* `TauCeti.glDualNumberReduction n A`: the reduction `GL n A[ε] →* GL n A` modulo `ε`.
* `TauCeti.glDualNumberKernel n A`: its kernel, the matrices congruent to `1` modulo `ε`.
* `TauCeti.dualNumberMatrix P Q`: the matrix with entries `P i j + ε Q i j`.
* `TauCeti.firstOrderMatrix P Q`: the invertible matrix `(1 + εQ) P`, for `P ∈ GL n A`.
* `TauCeti.firstOrderMatrixEquiv n A`: the isomorphism `Y ↦ 1 + εY` from matrices to the kernel.

## Main results

* `TauCeti.dualNumberMatrix_eq_zero_iff`: `P + εQ = 0` exactly when `P = 0` and `Q = 0`.
* `TauCeti.firstOrderMatrix_upperRightHom_sub_one_sq_eq_zero_iff`: for `U = [[1, 1], [0, 1]]`,
  `((1 + εQ) U - 1) ^ 2 = 0` exactly when `Q` is upper triangular of trace zero.
* `TauCeti.firstOrderMatrix_mul`: the multiplication rule for the matrices `(1 + εQ) P`.
* `TauCeti.firstOrderMatrix_conj`: conjugating `P` and `Q` by a matrix `g` over `A` conjugates
  `(1 + εQ) P` by `g`.
* `TauCeti.charpoly_firstOrderMatrix_conj` and `TauCeti.charpoly_firstOrderMatrix_smul`: the
  characteristic polynomial of `(1 + εQ) P` after conjugating `P` and `Q`, and after scaling `Q`.
* `TauCeti.charpoly_firstOrderMatrix_innerAut_sub`: for `Q = P Y P⁻¹ - Y` it is that of `P`.
* `TauCeti.eq_firstOrderMatrix`: every invertible matrix over `A[ε]` is of the form `(1 + εQ) P`.
* `TauCeti.mem_glDualNumberKernel_iff`: the kernel of the reduction consists of the `1 + εY`.
* `TauCeti.glDualNumberReduction_map_inlHom`: the inclusion `GL n A → GL n A[ε]` is a section of the
  reduction.
* `TauCeti.det_firstOrderMatrix`: `det((1 + εQ) P) = det P + ε tr(Q) det P`.
* `TauCeti.snd_det_eq_trace_of_fst_eq_one`: the first-order part of the determinant of a matrix
  congruent to `1` modulo `ε` is the trace of its first-order part.
-/

public section

open Matrix TrivSqZeroExt
open scoped DualNumber

namespace TauCeti

variable {A n : Type*} [CommRing A] [Fintype n] [DecidableEq n]

/-- The reduction `GL n A[ε] →* GL n A` modulo `ε`. -/
abbrev glDualNumberReduction (n A : Type*) [CommRing A] [Fintype n] [DecidableEq n] :
    GL n (DualNumber A) →* GL n A :=
  GeneralLinearGroup.map (fstHom A A A).toRingHom

/-- The kernel of the reduction `GL n A[ε] →* GL n A`: the invertible matrices congruent to the
identity modulo `ε`. -/
abbrev glDualNumberKernel (n A : Type*) [CommRing A] [Fintype n] [DecidableEq n] :
    Subgroup (GL n (DualNumber A)) :=
  (glDualNumberReduction n A).ker

/-- The matrix with entries `P i j + ε Q i j` over the dual numbers. -/
def dualNumberMatrix (P Q : Matrix n n A) : Matrix n n (DualNumber A) :=
  dualNumberEquiv.symm (inl P + inr Q)

theorem dualNumberEquiv_dualNumberMatrix (P Q : Matrix n n A) :
    dualNumberEquiv (dualNumberMatrix P Q) = inl P + inr Q :=
  dualNumberEquiv.apply_symm_apply _

@[simp]
theorem fst_dualNumberMatrix_apply (P Q : Matrix n n A) (i j : n) :
    (dualNumberMatrix P Q i j).fst = P i j := by
  simp only [dualNumberMatrix, dualNumberEquiv_symm_apply, fst_add, fst_inl,
    fst_inr, add_zero]
  exact fst_mk _ _

@[simp]
theorem snd_dualNumberMatrix_apply (P Q : Matrix n n A) (i j : n) :
    (dualNumberMatrix P Q i j).snd = Q i j := by
  simp only [dualNumberMatrix, dualNumberEquiv_symm_apply, snd_add, snd_inl,
    snd_inr, zero_add]
  exact snd_mk _ _

/-- The dual-number matrix `P + εQ` is zero exactly when `P` and `Q` are. -/
@[simp]
theorem dualNumberMatrix_eq_zero_iff (P Q : Matrix n n A) :
    dualNumberMatrix P Q = 0 ↔ P = 0 ∧ Q = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hP, hQ⟩ ↦ ?_⟩
  · ext i j
    simpa using congrArg fst (congrFun₂ h i j)
  · ext i j
    simpa using congrArg snd (congrFun₂ h i j)
  · ext i j : 2
    · simp [hP]
    · simp [hQ]

theorem dualNumberMatrix_mul (P Q P' Q' : Matrix n n A) :
    dualNumberMatrix P Q * dualNumberMatrix P' Q' =
      dualNumberMatrix (P * P') (P * Q' + Q * P') := by
  apply dualNumberEquiv.injective
  rw [map_mul, dualNumberEquiv_dualNumberMatrix, dualNumberEquiv_dualNumberMatrix,
    dualNumberEquiv_dualNumberMatrix]
  ext1 <;> simp

/-- The invertible matrix `(1 + εQ) P` over the dual numbers, for `P ∈ GL n A`: the unit
`1 + εQ` of the dual numbers over `Matrix n n A` (`TauCeti.dualNumberUnit Q`), transported to
`A[ε]`-valued matrices along `Matrix.dualNumberEquiv.symm`, times `P`. -/
def firstOrderMatrix (P : GL n A) (Q : Matrix n n A) : GL n (DualNumber A) :=
  Units.map (dualNumberEquiv (R := A) (n := n)).symm.toMonoidHom (dualNumberUnit Q) *
    GeneralLinearGroup.map (inlHom A A) P

@[simp]
theorem coe_firstOrderMatrix (P : GL n A) (Q : Matrix n n A) :
    (firstOrderMatrix P Q : Matrix n n (DualNumber A)) =
      dualNumberMatrix P (Q * (P : Matrix n n A)) := by
  have hP : dualNumberEquiv (GeneralLinearGroup.map (inlHom A A) P : Matrix n n (DualNumber A)) =
      inl (P : Matrix n n A) := by
    ext <;> simp [dualNumberEquiv_apply]
  have hQ : dualNumberEquiv (Units.map (dualNumberEquiv (R := A) (n := n)).symm.toMonoidHom
      (dualNumberUnit Q) : Matrix n n (DualNumber A)) = 1 + inr Q := by
    rw [Units.coe_map, ← coe_dualNumberUnit]
    exact dualNumberEquiv.apply_symm_apply _
  apply dualNumberEquiv.injective
  rw [dualNumberEquiv_dualNumberMatrix, firstOrderMatrix, Units.val_mul, map_mul, hP, hQ]
  ext1 <;> simp

theorem dualNumberEquiv_firstOrderMatrix (P : GL n A) (Q : Matrix n n A) :
    dualNumberEquiv (firstOrderMatrix P Q : Matrix n n (DualNumber A)) =
      inl (P : Matrix n n A) + inr (Q * P) := by
  rw [coe_firstOrderMatrix, dualNumberEquiv_dualNumberMatrix]

/-- **The square-zero condition at a first-order transvection.** For `U = [[1, 1], [0, 1]]` and a
matrix `Q` over `A`, the matrix `(1 + εQ) U` over the dual numbers satisfies
`((1 + εQ) U - 1) ^ 2 = 0` exactly when `Q` is upper triangular of trace zero. -/
theorem firstOrderMatrix_upperRightHom_sub_one_sq_eq_zero_iff (Q : Matrix (Fin 2) (Fin 2) A) :
    ((firstOrderMatrix (GeneralLinearGroup.upperRightHom (1 : A)) Q :
      Matrix (Fin 2) (Fin 2) A[ε]) - 1) ^ 2 = 0 ↔ Q 1 0 = 0 ∧ trace Q = 0 := by
  -- `(1 + εQ) U - 1 = (U - 1) + ε Q U`, and `(U - 1) ^ 2 = 0`.
  have h : (firstOrderMatrix (GeneralLinearGroup.upperRightHom (1 : A)) Q :
      Matrix (Fin 2) (Fin 2) A[ε]) - 1 =
      dualNumberMatrix !![0, 1; 0, 0] (Q * !![1, 1; 0, 1]) := by
    ext i j : 2 <;> fin_cases i <;> fin_cases j <;> simp
  rw [h, sq, dualNumberMatrix_mul, dualNumberMatrix_eq_zero_iff, eta_fin_two Q]
  suffices (Q 1 0 = 0 ∧ Q 1 0 + Q 1 1 + Q 0 0 = 0) ∧ Q 1 0 = 0 ↔
      Q 1 0 = 0 ∧ Q 0 0 + Q 1 1 = 0 by
    simpa [← Matrix.ext_iff, Fin.forall_fin_two, trace_fin_two] using this
  constructor
  · rintro ⟨⟨h10, htr⟩, -⟩
    exact ⟨h10, by linear_combination htr - h10⟩
  · rintro ⟨h10, htr⟩
    exact ⟨⟨h10, by linear_combination htr + h10⟩, h10⟩

/-- The product `(1 + εQ) P · (1 + εQ') P'` is `(1 + ε(Q + P Q' P⁻¹)) P P'`. -/
theorem firstOrderMatrix_mul (P P' : GL n A) (Q Q' : Matrix n n A) :
    firstOrderMatrix P Q * firstOrderMatrix P' Q' =
      firstOrderMatrix (P * P') (Q + (P : Matrix n n A) * Q' * (P⁻¹ : GL n A)) := by
  ext1
  rw [Units.val_mul, coe_firstOrderMatrix, coe_firstOrderMatrix, coe_firstOrderMatrix,
    dualNumberMatrix_mul]
  congr 1
  simp [add_mul, mul_assoc, add_comm]

@[simp]
theorem firstOrderMatrix_one_zero : firstOrderMatrix (1 : GL n A) 0 = 1 := by
  simp [firstOrderMatrix]

@[simp]
theorem firstOrderMatrix_inv (P : GL n A) (Q : Matrix n n A) :
    (firstOrderMatrix P Q)⁻¹ =
      firstOrderMatrix P⁻¹ (-((P⁻¹ : GL n A) * Q * (P : Matrix n n A))) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [firstOrderMatrix_mul, mul_inv_cancel, ← firstOrderMatrix_one_zero]
  congr 1
  simp [mul_assoc]

theorem firstOrderMatrix_one_inv (Y : Matrix n n A) :
    (firstOrderMatrix 1 Y)⁻¹ = firstOrderMatrix 1 (-Y) := by
  simp

@[simp]
theorem glDualNumberReduction_firstOrderMatrix (P : GL n A) (Q : Matrix n n A) :
    glDualNumberReduction n A (firstOrderMatrix P Q) = P := by
  ext i j
  simp [GeneralLinearGroup.map_apply]

/-- The matrix `Q` in `(1 + εQ) P` is unique. -/
theorem firstOrderMatrix_injective (P : GL n A) :
    Function.Injective (firstOrderMatrix P) := by
  intro Q Q' h
  have := congr_arg (fun M : GL n (DualNumber A) ↦
    (dualNumberEquiv (M : Matrix n n (DualNumber A))).snd) h
  simp only [dualNumberEquiv_firstOrderMatrix, snd_add, snd_inl, snd_inr, zero_add] at this
  exact P.isUnit.mul_right_cancel this

/-- Every invertible matrix over `A[ε]` is `(1 + εQ) P`, where `P` is its reduction. -/
theorem eq_firstOrderMatrix (M : GL n (DualNumber A)) :
    M = firstOrderMatrix (glDualNumberReduction n A M)
      ((dualNumberEquiv (M : Matrix n n (DualNumber A))).snd *
        ((glDualNumberReduction n A M)⁻¹ : GL n A)) := by
  ext1
  apply dualNumberEquiv.injective
  rw [dualNumberEquiv_firstOrderMatrix, mul_assoc, Units.inv_mul, mul_one]
  ext1
  · ext i j
    simp
  · simp

theorem firstOrderMatrix_one_mem_glDualNumberKernel (Y : Matrix n n A) :
    firstOrderMatrix 1 Y ∈ glDualNumberKernel n A :=
  MonoidHom.mem_ker.2 (glDualNumberReduction_firstOrderMatrix 1 Y)

/-- The kernel of the reduction modulo `ε` consists exactly of the matrices `1 + εY`. -/
theorem mem_glDualNumberKernel_iff (β : GL n (DualNumber A)) :
    β ∈ glDualNumberKernel n A ↔ ∃ Y : Matrix n n A, β = firstOrderMatrix 1 Y := by
  constructor
  · intro h
    have := eq_firstOrderMatrix β
    rw [MonoidHom.mem_ker.1 h, inv_one, Units.val_one, mul_one] at this
    exact ⟨_, this⟩
  · rintro ⟨Y, rfl⟩
    exact firstOrderMatrix_one_mem_glDualNumberKernel Y

/-- Every element of the kernel of the reduction modulo `ε` is `1 + εY` for a matrix `Y`. -/
theorem firstOrderMatrix_one_surjective :
    Function.Surjective (fun Y : Matrix n n A ↦
      (⟨firstOrderMatrix 1 Y, firstOrderMatrix_one_mem_glDualNumberKernel _⟩ :
        glDualNumberKernel n A)) := by
  rintro ⟨β, hβ⟩
  obtain ⟨Y, rfl⟩ := (mem_glDualNumberKernel_iff β).1 hβ
  exact ⟨Y, rfl⟩

/-- The matrix `(1 + ε0) P` is `P`, viewed over the dual numbers. -/
theorem firstOrderMatrix_zero_right (P : GL n A) :
    firstOrderMatrix P 0 = GeneralLinearGroup.map (inlHom A A) P := by
  simp [firstOrderMatrix]

/-- The matrix `P`, viewed over the dual numbers, reduces to `P` modulo `ε`. -/
@[simp]
theorem glDualNumberReduction_map_inlHom (P : GL n A) :
    glDualNumberReduction n A (GeneralLinearGroup.map (inlHom A A) P) = P := by
  rw [← firstOrderMatrix_zero_right, glDualNumberReduction_firstOrderMatrix]

/-- A homomorphism `ρ` to `GL n A`, viewed over the dual numbers, reduces to `ρ` modulo `ε`. -/
theorem glDualNumberReduction_comp_map_inlHom_comp {G : Type*} [MulOneClass G] (ρ : G →* GL n A) :
    (glDualNumberReduction n A).comp ((GeneralLinearGroup.map (inlHom A A)).comp ρ) = ρ :=
  MonoidHom.ext fun g ↦ glDualNumberReduction_map_inlHom (ρ g)

/-- The matrix `(1 + εQ) P` is the product of `1 + εQ` and `P`. -/
theorem firstOrderMatrix_one_mul_map (P : GL n A) (Q : Matrix n n A) :
    firstOrderMatrix 1 Q * GeneralLinearGroup.map (inlHom A A) P = firstOrderMatrix P Q := by
  simp [firstOrderMatrix]

/-- The isomorphism `Y ↦ 1 + εY` from the additive group of matrices to the kernel of the reduction
modulo `ε`. -/
noncomputable def firstOrderMatrixEquiv (n A : Type*) [CommRing A] [Fintype n] [DecidableEq n] :
    Multiplicative (Matrix n n A) ≃* glDualNumberKernel n A :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun Y ↦ ⟨firstOrderMatrix 1 Y.toAdd,
      firstOrderMatrix_one_mem_glDualNumberKernel _⟩) fun Y Z ↦ Subtype.ext <| by
        simp [firstOrderMatrix_mul])
    ⟨fun _ _ h ↦ Multiplicative.toAdd.injective
      (firstOrderMatrix_injective 1 (congrArg Subtype.val h)),
      firstOrderMatrix_one_surjective.comp Multiplicative.toAdd.surjective⟩

/-- Conjugating `R` and `Q` by `P` conjugates `(1 + εQ) R` by `P`, viewed over the dual numbers. -/
theorem firstOrderMatrix_conj (P R : GL n A) (Q : Matrix n n A) :
    firstOrderMatrix (MulAut.conj P R) (GeneralLinearGroup.innerAut P Q) =
      MulAut.conj (GeneralLinearGroup.map (inlHom A A) P) (firstOrderMatrix R Q) := by
  rw [MulAut.conj_apply, MulAut.conj_apply, eq_mul_inv_iff_mul_eq, ← firstOrderMatrix_zero_right,
    firstOrderMatrix_mul, firstOrderMatrix_mul]
  simp [GeneralLinearGroup.innerAut_apply]

/-- The condition `((1 + εQ) R - 1) ^ 2 = 0` is invariant under conjugating `R` and `Q` by the same
matrix. -/
theorem firstOrderMatrix_conj_sub_one_sq_eq_zero_iff (P R : GL n A) (Q : Matrix n n A) :
    ((firstOrderMatrix (MulAut.conj P R) (GeneralLinearGroup.innerAut P Q) :
      Matrix n n A[ε]) - 1) ^ 2 = 0 ↔ ((firstOrderMatrix R Q : Matrix n n A[ε]) - 1) ^ 2 = 0 := by
  let e := GeneralLinearGroup.innerAut (GeneralLinearGroup.map (inlHom A A) P)
  have h : (firstOrderMatrix (MulAut.conj P R) (GeneralLinearGroup.innerAut P Q) :
      Matrix n n A[ε]) = e (firstOrderMatrix R Q : Matrix n n A[ε]) := by
    rw [firstOrderMatrix_conj, GeneralLinearGroup.innerAut_apply, MulAut.conj_apply, Units.val_mul,
      Units.val_mul]
  rw [h, ← map_one e, ← map_sub, ← map_pow, EmbeddingLike.map_eq_zero_iff, map_one]

/-- Conjugating `R` and `Q` by the same matrix does not change the characteristic polynomial of
`(1 + εQ) R`. -/
theorem charpoly_firstOrderMatrix_conj (P R : GL n A) (Q : Matrix n n A) :
    (firstOrderMatrix (MulAut.conj P R) (GeneralLinearGroup.innerAut P Q) :
      Matrix n n A[ε]).charpoly = (firstOrderMatrix R Q : Matrix n n A[ε]).charpoly := by
  rw [firstOrderMatrix_conj, MulAut.conj_apply, Units.val_mul, Units.val_mul, coe_units_inv,
    charpoly_units_conj]

/-- For `Q = P Y P⁻¹ - Y`, the matrix `(1 + εQ) P` is the conjugate `(1 + εY)⁻¹ P (1 + εY)`, so its
characteristic polynomial is that of `P`. -/
theorem charpoly_firstOrderMatrix_innerAut_sub (P : GL n A) (Y : Matrix n n A) :
    (firstOrderMatrix P (GeneralLinearGroup.innerAut P Y - Y) : Matrix n n A[ε]).charpoly =
      (P : Matrix n n A).charpoly.map (inlHom A A) := by
  have h : firstOrderMatrix P (GeneralLinearGroup.innerAut P Y - Y) =
      (firstOrderMatrix 1 Y)⁻¹ * GeneralLinearGroup.map (inlHom A A) P * firstOrderMatrix 1 Y := by
    rw [← firstOrderMatrix_zero_right, firstOrderMatrix_one_inv, firstOrderMatrix_mul,
      firstOrderMatrix_mul]
    simp [sub_eq_neg_add, GeneralLinearGroup.innerAut_apply]
  rw [h, Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj',
    GeneralLinearGroup.val_map_apply, charpoly_map]

/-- Multiplying `Q` by `a` changes the characteristic polynomial of `(1 + εQ) P` by `ε ↦ a ε`. -/
theorem charpoly_firstOrderMatrix_smul (P : GL n A) (a : A) (Q : Matrix n n A) :
    (firstOrderMatrix P (a • Q) : Matrix n n A[ε]).charpoly =
      (firstOrderMatrix P Q : Matrix n n A[ε]).charpoly.map
        (TrivSqZeroExt.map (a • LinearMap.id : A →ₗ[A] A)).toRingHom := by
  rw [← charpoly_map]
  congr 1
  ext i j <;> simp

/-- The isomorphism `firstOrderMatrixEquiv` has the value `1 + εY` at `Y`. -/
@[simp]
theorem firstOrderMatrixEquiv_ofAdd (Y : Matrix n n A) :
    firstOrderMatrixEquiv n A (.ofAdd Y) =
      ⟨firstOrderMatrix 1 Y, firstOrderMatrix_one_mem_glDualNumberKernel Y⟩ :=
  (rfl)

/-- The isomorphism `Y ↦ 1 + εY` carries `Y ↦ P Y P⁻¹` to conjugation by `P`. -/
theorem firstOrderMatrixEquiv_conj (P : GL n A) (Y : Matrix n n A) :
    firstOrderMatrixEquiv n A (.ofAdd (P * Y * (P⁻¹ : GL n A))) =
      MulAut.conjNormal (GeneralLinearGroup.map (inlHom A A) P)
        (firstOrderMatrixEquiv n A (.ofAdd Y)) := by
  refine Subtype.ext ?_
  rw [MulAut.conjNormal_apply, firstOrderMatrixEquiv_ofAdd, firstOrderMatrixEquiv_ofAdd,
    ← MulAut.conj_apply, ← firstOrderMatrix_conj, map_one, GeneralLinearGroup.innerAut_apply]

/-- The determinant of `(1 + εQ) P` is `det P + ε tr(Q) det P`. -/
theorem det_firstOrderMatrix (P : GL n A) (Q : Matrix n n A) :
    det (firstOrderMatrix P Q : Matrix n n (DualNumber A)) =
      inl (det (P : Matrix n n A)) + inr (trace Q * det (P : Matrix n n A)) := by
  have h₁ : (1 + (ε : DualNumber A) • (inlHom A A).mapMatrix Q) = dualNumberMatrix 1 Q := by
    ext i j : 1
    by_cases h : i = j <;> ext1 <;> simp [h]
  have h₂ : (inlHom A A).mapMatrix (P : Matrix n n A) = dualNumberMatrix P 0 := by
    ext i j : 1
    ext1 <;> simp
  have hM : (firstOrderMatrix P Q : Matrix n n (DualNumber A)) =
      (1 + (ε : DualNumber A) • (inlHom A A).mapMatrix Q) *
        (inlHom A A).mapMatrix (P : Matrix n n A) := by
    rw [h₁, h₂, dualNumberMatrix_mul, one_mul, mul_zero, zero_add, coe_firstOrderMatrix]
  have ht : trace ((inlHom A A).mapMatrix Q) = inl (trace Q) := by
    simp [trace, inl_sum]
  rw [hM, det_mul, det_one_add_smul, ← RingHom.map_det, pow_two, DualNumber.eps_mul_eps,
    mul_zero, add_zero, ht]
  ext1 <;> simp

/-- A dual-number matrix whose classical part is the identity has determinant with first-order
part equal to the trace of its infinitesimal part. -/
theorem snd_det_eq_trace_of_fst_eq_one (M : Matrix n n (DualNumber A)) (hM : M.map fst = 1) :
    snd (det M) = trace (M.map snd) := by
  have hmatrix : M = (firstOrderMatrix 1 (M.map snd) : Matrix n n (DualNumber A)) := by
    rw [coe_firstOrderMatrix, Units.val_one, mul_one]
    ext i j : 1
    ext1
    · simpa using congr_fun (congr_fun hM i) j
    · simp
  conv_lhs => rw [hmatrix, det_firstOrderMatrix]
  simp

end TauCeti
