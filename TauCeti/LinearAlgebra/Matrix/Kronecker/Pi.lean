/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Kronecker product of a finite family of matrices

This file defines `Matrix.kroneckerPi`, the Kronecker product of a finite family of matrices
`A : ∀ s : S, Matrix (a s) (b s) R`, with entries `(β, α) ↦ ∏ s, A s (β s) (α s)`, and records
its compatibility with matrix multiplication, the identity matrix, entrywise homomorphisms,
transpose, and conjugate transpose.

## Main definitions

* `Matrix.kroneckerPi`: the Kronecker product of a finite family of matrices indexed by `S`.

## Main results

* `Matrix.kroneckerPi_apply`: entry formula for `Matrix.kroneckerPi`.
* `Matrix.kroneckerPi_mul`: `kroneckerPi` preserves matrix multiplication.
* `Matrix.kroneckerPi_one`: `kroneckerPi` of identity matrices is the identity matrix.
* `Matrix.kroneckerPi_map`: `kroneckerPi` commutes with entrywise monoid homomorphisms.
* `Matrix.kroneckerPi_transpose`: `kroneckerPi` commutes with transpose.
* `Matrix.kroneckerPi_conjTranspose`: `kroneckerPi` commutes with conjugate transpose.
-/

public section

namespace Matrix

variable {S : Type*} [Fintype S] {a b c : S → Type*}

/-- The Kronecker product of a finite family of matrices `A s`: the entry at `(β, α)` is the
product over `s` of the entries of `A s` at `(β s, α s)`. -/
def kroneckerPi {R : Type*} [CommMonoid R] (A : ∀ s : S, Matrix (a s) (b s) R) :
    Matrix (∀ s : S, a s) (∀ s : S, b s) R :=
  of fun β α ↦ ∏ s : S, A s (β s) (α s)

@[simp]
theorem kroneckerPi_apply {R : Type*} [CommMonoid R] (A : ∀ s : S, Matrix (a s) (b s) R)
    (β : ∀ s : S, a s) (α : ∀ s : S, b s) :
    kroneckerPi A β α = ∏ s : S, A s (β s) (α s) := by
  rw [kroneckerPi, of_apply]

/-- The Kronecker product of a finite family of matrix products is the product of their Kronecker
products. -/
theorem kroneckerPi_mul {R : Type*} [CommSemiring R] [DecidableEq S]
    [∀ s : S, Fintype (b s)] (A : ∀ s : S, Matrix (a s) (b s) R)
    (B : ∀ s : S, Matrix (b s) (c s) R) :
    kroneckerPi (fun s : S ↦ A s * B s) = kroneckerPi A * kroneckerPi B := by
  ext β α
  simp only [kroneckerPi_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

/-- The Kronecker product of identity matrices is the identity matrix. -/
@[simp]
theorem kroneckerPi_one {R : Type*} [CommMonoidWithZero R] [∀ s : S, DecidableEq (a s)] :
    kroneckerPi (fun s : S ↦ (1 : Matrix (a s) (a s) R)) = 1 := by
  ext β α
  simp only [kroneckerPi_apply, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ,
    forall_const, ← funext_iff]

/-- The Kronecker product commutes with entrywise monoid homomorphisms. -/
theorem kroneckerPi_map {R R' F : Type*} [CommMonoid R] [CommMonoid R']
    [FunLike F R R'] [MonoidHomClass F R R'] (A : ∀ s : S, Matrix (a s) (b s) R) (φ : F) :
    kroneckerPi (fun s : S ↦ (A s).map φ) = (kroneckerPi A).map φ := by
  ext β α
  simp only [kroneckerPi_apply, Matrix.map_apply, map_prod]

/-- The Kronecker product commutes with transpose. -/
@[simp]
theorem kroneckerPi_transpose {R : Type*} [CommMonoid R] (A : ∀ s : S, Matrix (a s) (b s) R) :
    kroneckerPi (fun s : S ↦ (A s)ᵀ) = (kroneckerPi A)ᵀ := by
  ext β α
  simp only [kroneckerPi_apply, Matrix.transpose_apply]

/-- The Kronecker product commutes with conjugate transpose. -/
@[simp]
theorem kroneckerPi_conjTranspose {R : Type*} [CommMonoid R] [StarMul R]
    (A : ∀ s : S, Matrix (a s) (b s) R) :
    kroneckerPi (fun s : S ↦ (A s).conjTranspose) = (kroneckerPi A).conjTranspose := by
  ext β α
  simp only [kroneckerPi_apply, Matrix.conjTranspose_apply, star_prod]

end Matrix
