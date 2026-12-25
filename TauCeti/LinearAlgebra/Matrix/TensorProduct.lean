/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Unique
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Tensor products of matrix algebras

This file records the finite-index form of the Kronecker equivalence for tensor products of
matrix algebras, the algebra homomorphisms that tensor a matrix by the identity on either side
(and their unital ⋆-algebra versions).

## Main results

* `Matrix.finOneAlgEquiv`: the canonical equivalence `A ≃ₐ[R] M₁(A)` using `Fin 1` indices.
* `Matrix.kroneckerTMulFinAlgEquiv`: matrix absorption
  `M_m(A) ⊗[R] M_n(B) ≃ₐ[R] M_(mn)(A ⊗[R] B)`.
* `Matrix.kroneckerFinAlgEquiv`: its scalar case `M_m(R) ⊗[R] M_n(R) ≃ₐ[R] M_(mn)(R)`.
* `Matrix.kroneckerOneAlgHom`, `Matrix.oneKroneckerAlgHom`: the `R`-algebra homomorphisms
  `A ↦ A ⊗ₖ 1` and `B ↦ 1 ⊗ₖ B`, for entries in any `R`-algebra.
* `Matrix.kroneckerOneStarAlgHom`, `Matrix.oneKroneckerStarAlgHom`: their unital ⋆-algebra
  versions, injective when the identity factor is nonempty
  (`Matrix.kroneckerOneStarAlgHom_injective`, `Matrix.oneKroneckerStarAlgHom_injective`).
* `Matrix.map_includeLeft_mul_map_includeRight_apply`: the product of a matrix over `A` and a
  matrix over `B`, both read in `A ⊗[R] B`, has entries `∑ k, M i k ⊗ₜ N k j`.
* `Matrix.map_tensorMap_comp_comulAlgHom`: if the coproduct of a square matrix `x` over a bialgebra
  is its matrix coproduct `Δ(x_ij) = ∑ k, x_ik ⊗ x_kj`, then following it by `f ⊗ f`, for an
  algebra morphism `f`, gives the matrix coproduct of `x.map f`.
-/

public section

open scoped Kronecker TensorProduct

namespace Matrix

/-- The canonical one-by-one matrix equivalence with `Fin 1` indices.

Unlike `(Matrix.uniqueAlgEquiv (m := Fin 1)).symm`, whose matrix ring carries the `Fintype` and
`DecidableEq` structures manufactured from `Unique`, this targets the matrix ring with the
standard instances on `Fin 1`, so it composes with other `Fin`-indexed matrix equivalences. -/
def finOneAlgEquiv (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    A ≃ₐ[R] Matrix (Fin 1) (Fin 1) A :=
  (uniqueAlgEquiv (m := Unit)).symm.trans (reindexAlgEquiv R A (Equiv.ofUnique Unit (Fin 1)))

/-- The one-by-one matrix equivalence sends a scalar to the constant one-by-one matrix. -/
@[simp]
theorem finOneAlgEquiv_apply (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    (a : A) (i j : Fin 1) : finOneAlgEquiv R A a i j = a := by
  simp [finOneAlgEquiv]

/-- The inverse one-by-one matrix equivalence extracts the unique entry. -/
@[simp]
theorem finOneAlgEquiv_symm_apply (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    (M : Matrix (Fin 1) (Fin 1) A) : (finOneAlgEquiv R A).symm M = M 0 0 := by
  simp [finOneAlgEquiv]

/-- **Matrix absorption**: `M_m(A) ⊗[R] M_n(B) ≃ₐ[R] M_(mn)(A ⊗[R] B)`, over any commutative
semiring `R` and any two `R`-algebras, in any two sizes. -/
def kroneckerTMulFinAlgEquiv (m n : ℕ) (R : Type*) [CommSemiring R] (A : Type*) [Semiring A]
    [Algebra R A] (B : Type*) [Semiring B] [Algebra R B] :
    Matrix (Fin m) (Fin m) A ⊗[R] Matrix (Fin n) (Fin n) B ≃ₐ[R]
      Matrix (Fin (m * n)) (Fin (m * n)) (A ⊗[R] B) :=
  (kroneckerTMulAlgEquiv (Fin m) (Fin n) R R A B).trans (reindexAlgEquiv R _ finProdFinEquiv)

/-- The finite-index matrix absorption equivalence sends a pure tensor to the reindexed
Kronecker tensor product. -/
@[simp]
theorem kroneckerTMulFinAlgEquiv_tmul (m n : ℕ) (R : Type*) [CommSemiring R]
    (A : Type*) [Semiring A] [Algebra R A] (B : Type*) [Semiring B] [Algebra R B]
    (a : Matrix (Fin m) (Fin m) A) (b : Matrix (Fin n) (Fin n) B) :
    kroneckerTMulFinAlgEquiv m n R A B (a ⊗ₜ[R] b) =
      reindex finProdFinEquiv finProdFinEquiv (a ⊗ₖₜ b) := by
  simp [kroneckerTMulFinAlgEquiv]

/-- The inverse finite-index matrix absorption equivalence sends a matrix unit at paired finite
indices with a pure-tensor coefficient to the tensor of the two corresponding matrix units. -/
@[simp]
theorem kroneckerTMulFinAlgEquiv_symm_single_tmul (m n : ℕ) (R : Type*)
    [CommSemiring R] (A : Type*) [Semiring A] [Algebra R A] (B : Type*) [Semiring B]
    [Algebra R B] (ia ja : Fin m) (ib jb : Fin n) (a : A) (b : B) :
    (kroneckerTMulFinAlgEquiv m n R A B).symm
        (single (finProdFinEquiv (ia, ib)) (finProdFinEquiv (ja, jb)) (a ⊗ₜ[R] b)) =
      single ia ja a ⊗ₜ[R] single ib jb b := by
  simp [AlgEquiv.symm_apply_eq, single_kroneckerTMul_single]

/-- The Kronecker product identifies `M_m(R) ⊗[R] M_n(R)` with `M_(mn)(R)`, with `Fin` indices. -/
def kroneckerFinAlgEquiv (m n : ℕ) (R : Type*) [CommSemiring R] :
    Matrix (Fin m) (Fin m) R ⊗[R] Matrix (Fin n) (Fin n) R ≃ₐ[R]
      Matrix (Fin (m * n)) (Fin (m * n)) R :=
  (kroneckerAlgEquiv (Fin m) (Fin n) R).trans (reindexAlgEquiv R R finProdFinEquiv)

/-- The finite-index Kronecker equivalence sends a pure tensor to the reindexed Kronecker
product. -/
@[simp]
theorem kroneckerFinAlgEquiv_tmul (m n : ℕ) (R : Type*) [CommSemiring R]
    (a : Matrix (Fin m) (Fin m) R) (b : Matrix (Fin n) (Fin n) R) :
    kroneckerFinAlgEquiv m n R (a ⊗ₜ[R] b) = reindex finProdFinEquiv finProdFinEquiv (a ⊗ₖ b) := by
  simp [kroneckerFinAlgEquiv]

section AlgHom

variable (R : Type*) {α m : Type*} (n : Type*) [CommSemiring R] [Semiring α] [Algebra R α]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Tensoring by the identity on the right, `A ↦ A ⊗ₖ 1`, as an `R`-algebra homomorphism, for
entries in any `R`-algebra `α`. -/
def kroneckerOneAlgHom : Matrix m m α →ₐ[R] Matrix (m × n) (m × n) α :=
  ((kroneckerTMulAlgEquiv m n R R α R).trans
    (Algebra.TensorProduct.rid R R α).mapMatrix).toAlgHom.comp Algebra.TensorProduct.includeLeft

/-- Tensoring by the identity on the left, `B ↦ 1 ⊗ₖ B`, as an `R`-algebra homomorphism, for
entries in any `R`-algebra `α`. -/
def oneKroneckerAlgHom : Matrix n n α →ₐ[R] Matrix (m × n) (m × n) α :=
  ((kroneckerTMulAlgEquiv m n R R R α).trans
    (Algebra.TensorProduct.lid R α).mapMatrix).toAlgHom.comp Algebra.TensorProduct.includeRight

variable {R n}

/-- The right identity tensor map has value `A ⊗ₖ 1`. -/
@[simp]
theorem kroneckerOneAlgHom_apply (A : Matrix m m α) :
    kroneckerOneAlgHom R n A = A ⊗ₖ (1 : Matrix n n α) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [kroneckerOneAlgHom, Matrix.one_apply]

/-- The left identity tensor map has value `1 ⊗ₖ B`. -/
@[simp]
theorem oneKroneckerAlgHom_apply (B : Matrix n n α) :
    oneKroneckerAlgHom R (m := m) n B = (1 : Matrix m m α) ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [oneKroneckerAlgHom, Matrix.one_apply]

/-- Tensoring by the identity `A ↦ A ⊗ₖ 1` is injective when the identity factor is nonempty. -/
theorem kroneckerOneAlgHom_injective [Nonempty n] :
    Function.Injective (kroneckerOneAlgHom R n (α := α) (m := m)) := fun A B h ↦
  ext fun i j ↦ by
    simpa [kronecker_apply] using congrFun₂ h (i, Classical.arbitrary n) (j, Classical.arbitrary n)

/-- Tensoring by the identity `B ↦ 1 ⊗ₖ B` is injective when the identity factor is nonempty. -/
theorem oneKroneckerAlgHom_injective [Nonempty m] :
    Function.Injective (oneKroneckerAlgHom R n (α := α) (m := m)) := fun A B h ↦
  ext fun i j ↦ by
    simpa [kronecker_apply] using congrFun₂ h (Classical.arbitrary m, i) (Classical.arbitrary m, j)

end AlgHom

section StarAlgHom

variable (R : Type*) {α m : Type*} (n : Type*) [CommSemiring R] [Semiring α] [StarRing α]
  [Algebra R α] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Tensoring by the identity on the right, `A ↦ A ⊗ₖ 1`, as a unital ⋆-algebra homomorphism
over `R`, for entries in any ⋆-semiring `α` that is an `R`-algebra. -/
def kroneckerOneStarAlgHom : Matrix m m α →⋆ₐ[R] Matrix (m × n) (m × n) α :=
  { kroneckerOneAlgHom R n with
    map_star' X := by
      simp [star_eq_conjTranspose, kronecker_one, blockDiagonal_conjTranspose] }

/-- Tensoring by the identity on the left, `B ↦ 1 ⊗ₖ B`, as a unital ⋆-algebra homomorphism
over `R`, for entries in any ⋆-semiring `α` that is an `R`-algebra. -/
def oneKroneckerStarAlgHom : Matrix n n α →⋆ₐ[R] Matrix (m × n) (m × n) α :=
  { oneKroneckerAlgHom R n with
    map_star' X := by
      simp [star_eq_conjTranspose, one_kronecker, blockDiagonal_conjTranspose,
        conjTranspose_submatrix] }

variable {R n}

@[simp]
theorem kroneckerOneStarAlgHom_apply (A : Matrix m m α) :
    kroneckerOneStarAlgHom R n A = A ⊗ₖ (1 : Matrix n n α) :=
  kroneckerOneAlgHom_apply A

@[simp]
theorem oneKroneckerStarAlgHom_apply (B : Matrix n n α) :
    oneKroneckerStarAlgHom R (m := m) n B = (1 : Matrix m m α) ⊗ₖ B :=
  oneKroneckerAlgHom_apply B

/-- Tensoring by the identity `A ↦ A ⊗ₖ 1` is injective when the identity factor is nonempty. -/
theorem kroneckerOneStarAlgHom_injective [Nonempty n] :
    Function.Injective (kroneckerOneStarAlgHom R n (α := α) (m := m)) :=
  kroneckerOneAlgHom_injective

/-- Tensoring by the identity `B ↦ 1 ⊗ₖ B` is injective when the identity factor is nonempty. -/
theorem oneKroneckerStarAlgHom_injective [Nonempty m] :
    Function.Injective (oneKroneckerStarAlgHom R n (α := α) (m := m)) :=
  oneKroneckerAlgHom_injective

end StarAlgHom

/-- The product of a matrix over `A` and a matrix over `B`, read in `A ⊗[R] B` through the
inclusions of the two tensor factors, has entries `∑ k, M i k ⊗ₜ N k j`. -/
theorem map_includeLeft_mul_map_includeRight_apply {R A B l m n : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] [Fintype m] (M : Matrix l m A)
    (N : Matrix m n B) (i : l) (j : n) :
    (M.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) *
        N.map (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B)) i j =
      ∑ k, M i k ⊗ₜ[R] N k j := by
  simp only [Matrix.mul_apply, map_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul]

/-- If the coproduct of a square matrix `x` over an `R`-bialgebra is its matrix coproduct
`Δ(x_ij) = ∑ k, x_ik ⊗ x_kj`, then following the coproduct by `f ⊗ f`, for an `R`-algebra morphism
`f`, gives the matrix coproduct of the image `x.map f`. -/
theorem map_tensorMap_comp_comulAlgHom {R A B n : Type*} [CommSemiring R] [Semiring A]
    [Bialgebra R A] [Semiring B] [Algebra R B] [Fintype n] (f : A →ₐ[R] B) {x : Matrix n n A}
    (hx : x.map (Bialgebra.comulAlgHom R A) =
      x.map (Algebra.TensorProduct.includeLeft (S := R)) *
        x.map Algebra.TensorProduct.includeRight) :
    x.map ((Algebra.TensorProduct.map f f).comp (Bialgebra.comulAlgHom R A)) =
      (x.map f).map (Algebra.TensorProduct.includeLeft (S := R)) *
        (x.map f).map Algebra.TensorProduct.includeRight := by
  ext i j
  simpa [Matrix.mul_apply] using
    congrArg (Algebra.TensorProduct.map f f) (congrFun (congrFun hx i) j)

end Matrix
