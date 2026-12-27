/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Multilinear.Basic
import TauCeti.Data.Fintype.Card.Embedding

/-!
# The polarizations of the coefficients of `det (1 + X A)`

For a square matrix `A` of size `n` over a commutative ring, the coefficient of `X ^ k` in
`det (1 + X A)` is the elementary symmetric function of degree `k` of the eigenvalues, the sum of
the principal minors of size `k`. It is a homogeneous polynomial of degree `k` in `A`. This file
writes it as the diagonal of a multilinear map: the map

`(A₁, …, A_k) ↦ ∑ f : Fin k → n, det (Aᵢ (f i) (f j))`

(`Matrix.detOneAddXSmulPolarization`) is symmetric, and its value at `(A, …, A)` is `k!` times the
coefficient (`Matrix.detOneAddXSmulPolarization_apply_const`). No division is needed, so this holds
over every commutative ring; in characteristic zero, the map divided by `k!` is the polarization of
the coefficient.

## Main definitions

* `Matrix.detOneAddXSmulPolarization`: the symmetric multilinear map above.
-/

public section

open Finset Polynomial
open scoped Nat

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

variable (n R) in
/-- The symmetric multilinear map `(A₁, …, A_k) ↦ ∑ f : Fin k → n, det (Aᵢ (f i) (f j))` of square
matrices. Its value at `(A, …, A)` is `k!` times the coefficient of `X ^ k` in `det (1 + X A)`
(`Matrix.detOneAddXSmulPolarization_apply_const`). -/
def detOneAddXSmulPolarization (k : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ Matrix n n R) R :=
  ∑ f : Fin k → n, (detRowAlternating (n := Fin k) (R := R)).toMultilinearMap.compLinearMap
    fun i ↦ LinearMap.pi fun j ↦ entryLinearMap R R (f i) (f j)

omit [DecidableEq n] in
theorem detOneAddXSmulPolarization_apply {k : ℕ} (A : Fin k → Matrix n n R) :
    detOneAddXSmulPolarization n R k A = ∑ f : Fin k → n, det (of fun i j ↦ A i (f i) (f j)) := by
  simp only [detOneAddXSmulPolarization, _root_.sum_apply]
  -- Each summand is the determinant of the matrix with rows `j ↦ Aᵢ (f i) (f j)` by definition.
  rfl

omit [DecidableEq n] in
/-- The map `Matrix.detOneAddXSmulPolarization` is symmetric. -/
theorem detOneAddXSmulPolarization_comp_perm {k : ℕ} (A : Fin k → Matrix n n R)
    (σ : Equiv.Perm (Fin k)) :
    detOneAddXSmulPolarization n R k (A ∘ σ) = detOneAddXSmulPolarization n R k A := by
  rw [detOneAddXSmulPolarization_apply, detOneAddXSmulPolarization_apply]
  refine Fintype.sum_equiv (σ.arrowCongr (Equiv.refl n)) _ _ fun f ↦ ?_
  rw [← det_submatrix_equiv_self σ (of fun i j ↦ A i _ _)]
  congr 1
  ext i j
  simp

omit [DecidableEq n] in
/-- In the sum of the determinants of `A.submatrix f f` over all tuples `f`, only the injective
tuples contribute: the others give a determinant with two equal rows. -/
private theorem sum_det_submatrix_eq_sum_embedding (A : Matrix n n R) (k : ℕ) :
    ∑ f : Fin k → n, det (A.submatrix f f) = ∑ e : Fin k ↪ n, det (A.submatrix e e) := by
  refine (Fintype.sum_of_injective (fun e : Fin k ↪ n ↦ ⇑e) DFunLike.coe_injective _ _
    (fun f hf ↦ ?_) fun e ↦ rfl).symm
  have hf' : ¬ Function.Injective f := fun h ↦ hf ⟨⟨f, h⟩, rfl⟩
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hf'
  exact det_zero_of_row_eq hne (funext fun l ↦ by simp [hij])

omit [Fintype n] in
/-- The principal minor on the indices listed by an injective tuple depends only on their set. -/
private theorem det_submatrix_embedding (A : Matrix n n R) {k : ℕ} (e : Fin k ↪ n) :
    det (A.submatrix e e) =
      det (A.submatrix (Subtype.val : univ.map e → n) (Subtype.val : univ.map e → n)) := by
  let σ : Fin k ≃ univ.map e :=
    (Equiv.ofInjective e e.injective).trans (Equiv.subtypeEquivRight fun x ↦ by simp)
  have hσ : Subtype.val ∘ σ = e := funext fun i ↦ by simp [σ]
  rw [← det_submatrix_equiv_self σ, submatrix_submatrix, hσ]

/-- The value of `Matrix.detOneAddXSmulPolarization` at `(A, …, A)` is `k!` times the coefficient of
`X ^ k` in `det (1 + X A)`: each principal minor of size `k` is counted once for each order of its
indices. -/
theorem detOneAddXSmulPolarization_apply_const (A : Matrix n n R) (k : ℕ) :
    detOneAddXSmulPolarization n R k (fun _ ↦ A) =
      k ! * (det (1 + (X : R[X]) • A.map C)).coeff k := by
  rw [detOneAddXSmulPolarization_apply, coeff_det_one_add_X_smul_eq_sum_minors, ← nsmul_eq_mul,
    ← TauCeti.sum_embedding_map_univ_eq_factorial_nsmul_sum_powersetCard fun T : Finset n ↦
      det (A.submatrix (Subtype.val : T → n) (Subtype.val : T → n))]
  exact (sum_det_submatrix_eq_sum_embedding A k).trans
    (sum_congr rfl fun e _ ↦ det_submatrix_embedding A e)

end Matrix
