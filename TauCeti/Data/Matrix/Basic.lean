/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic

/-!
# Change of coefficients of scalar matrices, matrices over a product, and matrix subrings

This file complements the `RingHom.mapMatrix`, `Matrix.prodEquiv` and `Subring.matrix` API of
`Mathlib.Data.Matrix.Basic`.

## Main results

* `Subring.mem_matrix`: membership in the matrix subring `S.matrix` is entrywise membership.
* `RingHom.mapMatrix_smul_one`: `f.mapMatrix` sends the scalar matrix `a • 1` to `f a • 1`.
* `RingHom.map_matrix_inv_mul_eq_self_of_mul_map_eq`: if `R * M.map σ = M` and `R * N.map σ = N`
  for an invertible matrix `M`, then `σ` fixes `M⁻¹ * N`.
* `Matrix.map_sub_smul_one`: the entrywise image of `A - c • 1` under a ring homomorphism `φ` is
  `A.map φ - φ c • 1`.
* `Matrix.map_fst_prodEquiv_symm`, `Matrix.map_snd_prodEquiv_symm`: the components of the matrix
  over `α × β` built from a pair of matrices are the two matrices of the pair.
* `Matrix.mul_eq_of_map_fst_of_map_snd`: a product of matrices over `A × B` is determined by its
  two components.
* `Matrix.mul_eq_of_forall_map_apply`: a product of matrices over `Π j, A j` is determined by its
  components.
-/

public section

namespace RingHom

/-- `f.mapMatrix` sends the scalar matrix `a • 1` to `f a • 1`. -/
theorem mapMatrix_smul_one {m α β : Type*} [Fintype m] [DecidableEq m]
    [NonAssocSemiring α] [NonAssocSemiring β] (f : α →+* β) (a : α) :
    f.mapMatrix (a • (1 : Matrix m m α)) = f a • 1 := by
  rw [f.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul f),
    Matrix.map_one _ (map_zero f) (map_one f)]

/-- If `M` is invertible with `R * M.map σ = M` and `R * N.map σ = N`, then `σ` fixes `M⁻¹ * N`. -/
theorem map_matrix_inv_mul_eq_self_of_mul_map_eq {κ B : Type*} [Fintype κ] [DecidableEq κ]
    [Semiring B] (σ : B →+* B) {R : Matrix κ κ B} {M : (Matrix κ κ B)ˣ} {N : Matrix κ κ B}
    (hM : R * M.val.map σ = M.val) (hN : R * N.map σ = N) :
    (M⁻¹.val * N).map σ = M⁻¹.val * N := by
  apply M.isUnit.mul_left_cancel
  calc M.val * (M⁻¹.val * N).map σ
      = R * (M.val.map σ * (M⁻¹.val * N).map σ) := by rw [← mul_assoc, hM]
    _ = R * (M.val * (M⁻¹.val * N)).map σ := by rw [← Matrix.map_mul]
    _ = N := by rw [← mul_assoc, M.mul_inv, one_mul, hN]
    _ = M.val * (M⁻¹.val * N) := by rw [← mul_assoc, M.mul_inv, one_mul]

end RingHom

namespace Subring

/-- A matrix lies in the matrix subring `S.matrix` exactly when all its entries lie in `S`. -/
@[simp]
theorem mem_matrix {n R : Type*} [Fintype n] [DecidableEq n] [NonAssocRing R] {S : Subring R}
    {M : Matrix n n R} : M ∈ S.matrix ↔ ∀ i j, M i j ∈ S :=
  .rfl

end Subring

namespace Matrix

/-- The entrywise image of `A - c • 1` under a ring homomorphism `φ` is `A.map φ - φ c • 1`. -/
@[simp]
theorem map_sub_smul_one {n B C : Type*} [DecidableEq n] [NonAssocRing B] [NonAssocRing C]
    (A : Matrix n n B) (c : B) (φ : B →+* C) :
    (A - c • (1 : Matrix n n B)).map φ = A.map φ - φ c • (1 : Matrix n n C) := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-! ### Matrices over a product -/

section Prod

variable {m n : Type*}

-- Not `@[simp]`: `Matrix.prodEquiv_symm_apply` already rewrites the left-hand side.
/-- The first component of the matrix over `α × β` with components `p.1` and `p.2` is `p.1`. -/
theorem map_fst_prodEquiv_symm {α β : Type*} (p : Matrix m n α × Matrix m n β) :
    ((prodEquiv m n α β).symm p).map Prod.fst = p.1 := by
  simpa only [prodEquiv_apply] using congrArg Prod.fst ((prodEquiv m n α β).apply_symm_apply p)

-- Not `@[simp]`: `Matrix.prodEquiv_symm_apply` already rewrites the left-hand side.
/-- The second component of the matrix over `α × β` with components `p.1` and `p.2` is `p.2`. -/
theorem map_snd_prodEquiv_symm {α β : Type*} (p : Matrix m n α × Matrix m n β) :
    ((prodEquiv m n α β).symm p).map Prod.snd = p.2 := by
  simpa only [prodEquiv_apply] using congrArg Prod.snd ((prodEquiv m n α β).apply_symm_apply p)

/-- A product of matrices over `A × B` is determined by its two components: both component maps
are multiplicative. -/
theorem mul_eq_of_map_fst_of_map_snd {A B ν : Type*} [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [Fintype ν] {P : Matrix m ν (A × B)} {Q : Matrix ν n (A × B)}
    {R : Matrix m n (A × B)} (hfst : P.map Prod.fst * Q.map Prod.fst = R.map Prod.fst)
    (hsnd : P.map Prod.snd * Q.map Prod.snd = R.map Prod.snd) : P * Q = R := by
  refine (prodEquiv m n A B).injective (Prod.ext ?_ ?_)
  · simpa only [prodEquiv_apply, ← NonUnitalRingHom.coe_fst, ← Matrix.map_mul] using hfst
  · simpa only [prodEquiv_apply, ← NonUnitalRingHom.coe_snd, ← Matrix.map_mul] using hsnd

end Prod

/-! ### Matrices over a product of a family -/

section Pi

variable {m n : Type*}

/-- A product of matrices over a product `Π j, A j` of semirings is determined by its
components: evaluation at each `j` is multiplicative. -/
theorem mul_eq_of_forall_map_apply {J ν : Type*} {A : J → Type*}
    [∀ j, NonUnitalNonAssocSemiring (A j)] [Fintype ν] {P : Matrix m ν (∀ j, A j)}
    {Q : Matrix ν n (∀ j, A j)} {R : Matrix m n (∀ j, A j)}
    (h : ∀ j, P.map (· j) * Q.map (· j) = R.map (· j)) : P * Q = R := by
  ext a b j
  simpa [Matrix.mul_apply] using congr_fun₂ (h j) a b

end Pi

end Matrix
