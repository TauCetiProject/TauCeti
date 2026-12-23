/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Tensor.Basic

/-!
# Multi-place tensor embeddings and tensor compounds for dual Weyl modules

Let `Φ` be a finite index type (of places), `N, N', N'' : Φ → ℕ`, and `μ : Φ → YoungDiagram`.
Taking the Kronecker product `Matrix.kroneckerPi` of the one-place tensor embeddings
`TauCeti.DualWeylModule.tensorEmbedding` and tensor compounds
`TauCeti.DualWeylModule.tensorCompound` yields the multi-place objects `prodTensorEmbedding` and
`prodTensorCompound`.

This lifts the integral tensor model of `DualWeylModule.Tensor.Basic` to arbitrary finite families
of places: base change, integrality (`ιᴴ = ιᵀ`), identity submatrix on semistandard rows, vector
injectivity, functoriality of `prodTensorCompound` (identity, multiplicativity, transpose, base
change), and intertwining `ι * S(g) = Λ(g) * ι` with multi-place Schur matrices.

## Main definitions

* `TauCeti.DualWeylModule.prodEvalVector`: entrywise product of the one-place evaluation vectors
  `evalVector (μ τ) (hμ τ) (x τ)`.
* `TauCeti.DualWeylModule.prodTensorEmbedding`: Kronecker product of the one-place tensor
  embeddings `tensorEmbedding R (N τ) (μ τ)`.
* `TauCeti.DualWeylModule.prodTensorCompound`: Kronecker product of the one-place tensor
  compounds `tensorCompound (μ τ) (g τ)`.

## Main results

* `TauCeti.DualWeylModule.prodTensorEmbedding_def`,
  `TauCeti.DualWeylModule.prodTensorEmbedding_apply`,
  `TauCeti.DualWeylModule.prodTensorEmbedding_map`,
  `TauCeti.DualWeylModule.conjTranspose_prodTensorEmbedding`: defining formula, entry formula,
  base change, and integrality (`ιᴴ = ιᵀ`).
* `TauCeti.DualWeylModule.submatrix_prodTensorEmbedding_ofBoundedSSYT`,
  `TauCeti.DualWeylModule.leftInverse_comp_ofBoundedSSYT_prodTensorEmbedding_mulVec`, and
  `TauCeti.DualWeylModule.prodTensorEmbedding_mulVec_injective`: the semistandard rows of
  `prodTensorEmbedding` form the identity matrix, giving a canonical left inverse and injectivity
  of `prodTensorEmbedding` on vectors.
* `TauCeti.DualWeylModule.prodEvalVector_def`, `TauCeti.DualWeylModule.prodEvalVector_apply`,
  `TauCeti.DualWeylModule.prodEvalVector_map`, `TauCeti.DualWeylModule.prodEvalVector_one`, and
  `TauCeti.DualWeylModule.prodTensorEmbedding_mulVec_prodEvalVector_apply`: defining formula, entry
  formula, base change, value at the identity matrices (the coordinate vector of the highest weight
  tableaux), and action of `prodTensorEmbedding` on product evaluation vectors.
* `TauCeti.DualWeylModule.prodTensorCompound_def`,
  `TauCeti.DualWeylModule.prodTensorCompound_apply`,
  `TauCeti.DualWeylModule.prodTensorCompound_map`,
  `TauCeti.DualWeylModule.prodTensorCompound_one`,
  `TauCeti.DualWeylModule.prodTensorCompound_mul`,
  `TauCeti.DualWeylModule.transpose_prodTensorCompound`: defining formula, entry formula, base
  change, identity, multiplicativity, and transpose compatibility for `prodTensorCompound`.
* `TauCeti.DualWeylModule.prodTensorEmbedding_mul_kroneckerPi_schurMatrix`: intertwining
  `ι * S(g) = Λ(g) * ι` for rectangular families `g`.

## References

* K. Akin, D. A. Buchsbaum, and J. Weyman, *Schur functors and Schur complexes*, Adv. Math.
  **44** (1982), 207–278.

Adapted from `src/Lib/GLn/SchurModule/TensorModel.lean` (`New.fillingMatrix`, `New.minorsMatrix`,
`New.fillingMatrixOver_mul_schur`) in `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ]
variable {N N' N'' : Φ → ℕ}

variable (R N) in
/-- The multi-place tensor embedding `ι`, defined as the Kronecker product of the one-place
tensor embeddings `tensorEmbedding R (N τ) (μ τ)`. -/
noncomputable def prodTensorEmbedding (μ : Φ → YoungDiagram) :
    Matrix (∀ τ : Φ, ColumnStrictFilling (N τ) (μ τ))
      (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R :=
  kroneckerPi fun τ ↦ tensorEmbedding R (N τ) (μ τ)

/-- Defining formula for `prodTensorEmbedding`. -/
theorem prodTensorEmbedding_def (μ : Φ → YoungDiagram) :
    prodTensorEmbedding R N μ = kroneckerPi fun τ ↦ tensorEmbedding R (N τ) (μ τ) :=
  (rfl)

/-- Entry formula for `prodTensorEmbedding`. -/
@[simp]
theorem prodTensorEmbedding_apply (μ : Φ → YoungDiagram)
    (S : ∀ τ : Φ, ColumnStrictFilling (N τ) (μ τ)) (U : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    prodTensorEmbedding R N μ S U = ∏ τ : Φ, tensorEmbedding R (N τ) (μ τ) (S τ) (U τ) :=
  kroneckerPi_apply _ S U

/-- Base change of `prodTensorEmbedding` along any ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem prodTensorEmbedding_map {S : Type*} [CommRing S] (φ : R →+* S) (μ : Φ → YoungDiagram) :
    (prodTensorEmbedding R N μ).map φ = prodTensorEmbedding S N μ := by
  rw [prodTensorEmbedding, map_kroneckerPi]
  simp only [prodTensorEmbedding, tensorEmbedding_map]

/-- The entries of `prodTensorEmbedding` are integers, so its conjugate transpose equals its
transpose over every commutative star ring. -/
@[simp]
theorem conjTranspose_prodTensorEmbedding [StarRing R] (μ : Φ → YoungDiagram) :
    (prodTensorEmbedding R N μ)ᴴ = (prodTensorEmbedding R N μ)ᵀ := by
  simp only [prodTensorEmbedding, conjTranspose_kroneckerPi, transpose_kroneckerPi,
    conjTranspose_tensorEmbedding]

/-- Restricting the rows of `prodTensorEmbedding` to the semistandard tableaux gives the identity
matrix. -/
@[simp]
theorem submatrix_prodTensorEmbedding_ofBoundedSSYT (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] :
    (prodTensorEmbedding R N μ).submatrix
        (fun T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ) ↦
          fun τ ↦ ColumnStrictFilling.ofBoundedSSYT (T τ)) id = 1 := by
  ext T U
  have h (τ : Φ) : tensorEmbedding R (N τ) (μ τ) (ColumnStrictFilling.ofBoundedSSYT (T τ)) (U τ) =
      (1 : Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) R) (T τ) (U τ) :=
    congrFun (congrFun (submatrix_tensorEmbedding_ofBoundedSSYT (R := R) (N := N τ) (μ := μ τ))
      (T τ)) (U τ)
  simp only [submatrix_apply, id_eq, prodTensorEmbedding_apply, h, Matrix.one_apply,
    Finset.prod_boole, Finset.mem_univ, forall_const, ← funext_iff]

/-- Restricting `prodTensorEmbedding R N μ *ᵥ u` to the semistandard rows recovers `u`. -/
theorem leftInverse_comp_ofBoundedSSYT_prodTensorEmbedding_mulVec [DecidableEq Φ]
    (μ : Φ → YoungDiagram) :
    Function.LeftInverse
      (fun v : (∀ τ : Φ, ColumnStrictFilling (N τ) (μ τ)) → R ↦
        v ∘ fun (T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) τ ↦
          ColumnStrictFilling.ofBoundedSSYT (T τ))
      (prodTensorEmbedding R N μ).mulVec := by
  classical
  intro u
  have h₁ := submatrix_mulVec_equiv (prodTensorEmbedding R N μ) u
    (fun (T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) τ ↦
      ColumnStrictFilling.ofBoundedSSYT (T τ)) (Equiv.refl _)
  simp only [Equiv.coe_refl, Equiv.refl_symm, Function.comp_id,
    submatrix_prodTensorEmbedding_ofBoundedSSYT, one_mulVec] at h₁
  exact h₁.symm

/-- The multi-place tensor embedding is injective on vectors. -/
theorem prodTensorEmbedding_mulVec_injective [DecidableEq Φ] (μ : Φ → YoungDiagram) :
    Function.Injective (prodTensorEmbedding R N μ).mulVec :=
  (leftInverse_comp_ofBoundedSSYT_prodTensorEmbedding_mulVec μ).injective

/-- The **product evaluation vector** of a family of matrices `x` with `n τ ≥ (μ τ).colLen 0`
columns: the entrywise product over `τ` of the one-place evaluation vectors
`evalVector (μ τ) (hμ τ) (x τ)`. -/
noncomputable def prodEvalVector {n : Φ → ℕ} (μ : Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) (x : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) → R :=
  fun T ↦ ∏ τ : Φ, evalVector (μ τ) (hμ τ) (x τ) (T τ)

/-- Defining formula for `prodEvalVector`. -/
theorem prodEvalVector_def {n : Φ → ℕ} (μ : Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) (x : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    prodEvalVector μ hμ x = fun T ↦ ∏ τ : Φ, evalVector (μ τ) (hμ τ) (x τ) (T τ) :=
  (rfl)

/-- Entry formula for `prodEvalVector`. -/
@[simp]
theorem prodEvalVector_apply {n : Φ → ℕ} (μ : Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) (x : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R)
    (T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    prodEvalVector μ hμ x T = ∏ τ : Φ, evalVector (μ τ) (hμ τ) (x τ) (T τ) :=
  (rfl)

/-- **Base change of product evaluation vectors.** The product evaluation vector of the image of
`x` under a homomorphism of commutative rings `φ : R →+* S` is the image of the product evaluation
vector of `x`. -/
@[simp]
theorem prodEvalVector_map {S : Type*} [CommRing S] {n : Φ → ℕ} (μ : Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) (φ : R →+* S)
    (x : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    prodEvalVector μ hμ (fun τ ↦ (x τ).map φ) = φ ∘ prodEvalVector μ hμ x := by
  funext T
  simp only [Function.comp_apply, prodEvalVector_apply, evalVector_map, map_prod]

/-- The product evaluation vector of the family of identity matrices is the coordinate vector of
the family of highest weight tableaux. -/
@[simp]
theorem prodEvalVector_one (μ : Φ → YoungDiagram) [DecidableEq (∀ τ, BoundedSSYT (N τ) (μ τ))]
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) :
    prodEvalVector μ hμ (fun τ ↦ (1 : Matrix (Fin (N τ)) (Fin (N τ)) R)) =
      Pi.single (fun τ ↦ BoundedSSYT.highestWeight (μ τ) (hμ τ)) 1 := by
  classical
  funext T
  simp only [prodEvalVector_apply, evalVector_one_eq_single_highestWeight, Pi.single_apply,
    Finset.prod_boole, Finset.mem_univ, forall_const, ← funext_iff]

/-- Action of `prodTensorEmbedding` on a product evaluation vector: the `S`-entry is the product
over `τ` of the evaluated bideterminants of `(S τ).filling` at `x τ`, whenever each `μ τ` has at
most `n τ` rows. -/
theorem prodTensorEmbedding_mulVec_prodEvalVector_apply [DecidableEq Φ] {n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (x : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R)
    (S : ∀ τ : Φ, ColumnStrictFilling (N τ) (μ τ)) :
    (prodTensorEmbedding R N μ *ᵥ prodEvalVector μ hμ x) S =
      ∏ τ : Φ, MvPolynomial.eval (fun p ↦ x τ p.1 p.2)
        (bideterminant R (μ τ) (hμ τ) (S τ).filling) := by
  rw [prodTensorEmbedding_def, prodEvalVector_def, kroneckerPi_mulVec_prod]
  exact Finset.prod_congr rfl fun τ _ ↦ tensorEmbedding_mulVec_evalVector_apply (hμ τ) (x τ) (S τ)

/-- The multi-place tensor compound `Λ(g)`, defined as the Kronecker product of the one-place
tensor compounds `tensorCompound (μ τ) (g τ)`. -/
noncomputable def prodTensorCompound (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    Matrix (∀ τ : Φ, ColumnStrictFilling (N' τ) (μ τ))
      (∀ τ : Φ, ColumnStrictFilling (N τ) (μ τ)) R :=
  kroneckerPi fun τ ↦ tensorCompound (μ τ) (g τ)

/-- Defining formula for `prodTensorCompound`. -/
theorem prodTensorCompound_def (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodTensorCompound μ g = kroneckerPi fun τ ↦ tensorCompound (μ τ) (g τ) :=
  (rfl)

/-- Entry formula for `prodTensorCompound`. -/
@[simp]
theorem prodTensorCompound_apply (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R)
    (S : ∀ τ : Φ, ColumnStrictFilling (N' τ) (μ τ))
    (T : ∀ τ : Φ, ColumnStrictFilling (N τ) (μ τ)) :
    prodTensorCompound μ g S T = ∏ τ : Φ, tensorCompound (μ τ) (g τ) (S τ) (T τ) :=
  kroneckerPi_apply _ S T

/-- Base change of `prodTensorCompound` along any ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem prodTensorCompound_map {S : Type*} [CommRing S] (φ : R →+* S) (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodTensorCompound μ (fun τ ↦ (g τ).map φ) = (prodTensorCompound μ g).map φ := by
  simp only [prodTensorCompound, tensorCompound_map, map_kroneckerPi]

/-- The multi-place tensor compound of the identity family is the identity matrix. -/
@[simp]
theorem prodTensorCompound_one (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (ColumnStrictFilling (N τ) (μ τ))] :
    prodTensorCompound μ (fun τ ↦ (1 : Matrix (Fin (N τ)) (Fin (N τ)) R)) = 1 := by
  classical
  simp only [prodTensorCompound, tensorCompound_one, kroneckerPi_one]

/-- Multiplicativity of `prodTensorCompound` on rectangular families. -/
@[simp]
theorem prodTensorCompound_mul [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N'' τ)) (Fin (N' τ)) R)
    (h : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodTensorCompound μ (fun τ ↦ g τ * h τ) = prodTensorCompound μ g * prodTensorCompound μ h := by
  simp only [prodTensorCompound, tensorCompound_mul, kroneckerPi_mul]

/-- Transpose compatibility for `prodTensorCompound`. -/
@[simp]
theorem transpose_prodTensorCompound (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    (prodTensorCompound μ g)ᵀ = prodTensorCompound μ (fun τ ↦ (g τ)ᵀ) := by
  simp only [prodTensorCompound, transpose_kroneckerPi, tensorCompound_transpose]

/-- **Intertwining of `prodTensorEmbedding` with multi-place Schur matrices**:
`ι * S(g) = Λ(g) * ι` for every family of rectangular matrices `g`. -/
theorem prodTensorEmbedding_mul_kroneckerPi_schurMatrix [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodTensorEmbedding R N' μ * kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)) =
      prodTensorCompound μ g * prodTensorEmbedding R N μ := by
  simp only [prodTensorEmbedding, prodTensorCompound, ← kroneckerPi_mul,
    tensorEmbedding_mul_schurMatrix]

end DualWeylModule

end TauCeti
