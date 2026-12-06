/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Multi-place Gram matrices and tensor embeddings for dual Weyl modules

Let `Φ` be a finite index type (of places), `N, N' : Φ → ℕ`, and `μ : Φ → YoungDiagram`. Taking
the Kronecker product `Matrix.kroneckerPi` of the one-place tensor embeddings
`TauCeti.DualWeylModule.tensorEmbedding`, tensor compounds `TauCeti.DualWeylModule.tensorCompound`,
and Gram matrices `TauCeti.DualWeylModule.gramMatrix` yields the multi-place objects
`prodTensorEmbedding`, `prodTensorCompound`, and `prodGramMatrix`, together with the multi-place
Weyl kernel `prodWeylKernel`.

This lifts the integral tensor model and Gram matrix theory to arbitrary finite families of places:
intertwining with multi-place Schur matrices, base change, the factorization `G = ιᵀ * ι`, symmetry,
positive definiteness over ordered star rings, transpose adjointness `G * S(g) = S(gᵀ)ᵀ * G`, and
the kernel expansion `K(x, y) = ev_x ⬝ᵥ (G *ᵥ ev_y)`.

## Main definitions

* `TauCeti.DualWeylModule.prodTensorEmbedding`: Kronecker product of the one-place tensor
  embeddings `tensorEmbedding R (N τ) (μ τ)`.
* `TauCeti.DualWeylModule.prodTensorCompound`: Kronecker product of the one-place tensor
  compounds `tensorCompound (μ τ) (g τ)`.
* `TauCeti.DualWeylModule.prodGramMatrix`: Kronecker product of the one-place Gram matrices
  `gramMatrix R (N τ) (μ τ)`.
* `TauCeti.DualWeylModule.prodWeylKernel`: product over `τ` of the one-place Weyl kernels
  `weylKernel (μ τ) (hμ τ) (x τ) (y τ)`.

## Main results

* `TauCeti.DualWeylModule.prodTensorEmbedding_map`,
  `TauCeti.DualWeylModule.conjTranspose_prodTensorEmbedding`,
  `TauCeti.DualWeylModule.prodTensorEmbedding_mul_kroneckerPi_schurMatrix`: base change,
  integrality (`ιᴴ = ιᵀ`), and intertwining `ι * S(g) = Λ(g) * ι`.
* `TauCeti.DualWeylModule.submatrix_prodTensorEmbedding_ofBoundedSSYT` and
  `TauCeti.DualWeylModule.prodTensorEmbedding_mulVec_injective`: the semistandard rows of
  `prodTensorEmbedding` form the identity matrix, so `prodTensorEmbedding` is injective on vectors.
* `TauCeti.DualWeylModule.prodGramMatrix_map`,
  `TauCeti.DualWeylModule.prodGramMatrix_eq_transpose_mul_self`,
  `TauCeti.DualWeylModule.isSymm_prodGramMatrix`,
  `TauCeti.DualWeylModule.transpose_prodGramMatrix`, and
  `TauCeti.DualWeylModule.posDef_prodGramMatrix`: base change, factorization `G = ιᵀ * ι`,
  symmetry, and positive definiteness over any commutative star ring with translation-invariant
  partial order satisfying `0 < star x * x` for `x ≠ 0`.
* `TauCeti.DualWeylModule.prodGramMatrix_mul_kroneckerPi_schurMatrix`: transpose adjointness
  `G * S(g) = S(gᵀ)ᵀ * G` for rectangular families `g`.
* `TauCeti.DualWeylModule.prodWeylKernel_map` and
  `TauCeti.DualWeylModule.prodWeylKernel_eq_dotProduct_prodGramMatrix_mulVec`: base change and
  kernel expansion `K(x, y) = ev_x ⬝ᵥ (G *ᵥ ev_y)`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., AMS (2003).
* R. Goodman and N. R. Wallach, *Symmetry, Representations, and Invariants*, Springer (2009),
  ch. 5.
* K. Akin, D. A. Buchsbaum, and J. Weyman, *Schur functors and Schur complexes*, Adv. Math.
  **44** (1982), 207–278.

Adapted from `src/Lib/GLn/SchurModule/TensorModel.lean` (`New.fillingMatrixOver_mul_schur`),
`src/Lib/GLn/SchurModule/Basic.lean` (`New.sum_weylGram_smul_eq_weylKernel_of_exists`), and
`src/Lib/GLn/SchurModule/WeylKernel.lean` (`New.fillingMatrix_transpose_mul_self`,
`New.weylGram_isSymm`, `New.weylGramOver_posDef`, `New.weylGramOver_mul_schur`) in `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ]
variable {N N' : Φ → ℕ}

/-! ### Multi-place tensor embedding and tensor compound -/

variable (R N) in
/-- The multi-place tensor embedding `ι`, defined as the Kronecker product of the one-place
tensor embeddings `tensorEmbedding R (N τ) (μ τ)`. -/
noncomputable def prodTensorEmbedding (μ : Φ → YoungDiagram) :
    Matrix (∀ τ : Φ, ColumnStrictFilling (N τ) (μ τ))
      (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R :=
  kroneckerPi fun τ ↦ tensorEmbedding R (N τ) (μ τ)

/-- Entry formula for `prodTensorEmbedding`. -/
@[simp]
theorem prodTensorEmbedding_apply (μ : Φ → YoungDiagram)
    (S : ∀ τ : Φ, ColumnStrictFilling (N τ) (μ τ)) (U : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    prodTensorEmbedding R N μ S U = ∏ τ : Φ, tensorEmbedding R (N τ) (μ τ) (S τ) (U τ) :=
  kroneckerPi_apply _ S U

/-- Base change of `prodTensorEmbedding` along any ring homomorphism `φ : R →+* S`. -/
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

/-- The multi-place tensor embedding is injective on vectors. -/
theorem prodTensorEmbedding_mulVec_injective [DecidableEq Φ] (μ : Φ → YoungDiagram) :
    Function.Injective (prodTensorEmbedding R N μ).mulVec := by
  classical
  intro v w hvw
  have h (u : (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) → R) :
      u = (prodTensorEmbedding R N μ *ᵥ u) ∘
        fun (T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) τ ↦
          ColumnStrictFilling.ofBoundedSSYT (T τ) := by
    have h₁ := submatrix_mulVec_equiv (prodTensorEmbedding R N μ) u
      (fun (T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) τ ↦
        ColumnStrictFilling.ofBoundedSSYT (T τ)) (Equiv.refl _)
    simp only [Equiv.coe_refl, Equiv.refl_symm, Function.comp_id,
      submatrix_prodTensorEmbedding_ofBoundedSSYT, one_mulVec] at h₁
    exact h₁
  rw [h v, h w, hvw]

/-- The multi-place tensor compound `Λ(g)`, defined as the Kronecker product of the one-place
tensor compounds `tensorCompound (μ τ) (g τ)`. -/
noncomputable def prodTensorCompound (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    Matrix (∀ τ : Φ, ColumnStrictFilling (N' τ) (μ τ))
      (∀ τ : Φ, ColumnStrictFilling (N τ) (μ τ)) R :=
  kroneckerPi fun τ ↦ tensorCompound (μ τ) (g τ)

/-- Entry formula for `prodTensorCompound`. -/
@[simp]
theorem prodTensorCompound_apply (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R)
    (S : ∀ τ : Φ, ColumnStrictFilling (N' τ) (μ τ))
    (T : ∀ τ : Φ, ColumnStrictFilling (N τ) (μ τ)) :
    prodTensorCompound μ g S T = ∏ τ : Φ, tensorCompound (μ τ) (g τ) (S τ) (T τ) :=
  kroneckerPi_apply _ S T

/-- **Intertwining of `prodTensorEmbedding` with multi-place Schur matrices**:
`ι * S(g) = Λ(g) * ι` for every family of rectangular matrices `g`. -/
theorem prodTensorEmbedding_mul_kroneckerPi_schurMatrix [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodTensorEmbedding R N' μ * kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)) =
      prodTensorCompound μ g * prodTensorEmbedding R N μ := by
  simp only [prodTensorEmbedding, prodTensorCompound, ← kroneckerPi_mul,
    tensorEmbedding_mul_schurMatrix]

/-! ### Multi-place Gram matrix and Weyl kernel -/

variable (R N) in
/-- The multi-place Gram matrix `G`, defined as the Kronecker product of the one-place Gram
matrices `gramMatrix R (N τ) (μ τ)`. -/
noncomputable def prodGramMatrix (μ : Φ → YoungDiagram) :
    Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R :=
  kroneckerPi fun τ ↦ gramMatrix R (N τ) (μ τ)

/-- Entry formula for `prodGramMatrix`. -/
@[simp]
theorem prodGramMatrix_apply (μ : Φ → YoungDiagram)
    (T U : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    prodGramMatrix R N μ T U = ∏ τ : Φ, gramMatrix R (N τ) (μ τ) (T τ) (U τ) :=
  kroneckerPi_apply _ T U

/-- Base change of `prodGramMatrix` along any ring homomorphism `φ : R →+* S`. -/
theorem prodGramMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) (μ : Φ → YoungDiagram) :
    (prodGramMatrix R N μ).map φ = prodGramMatrix S N μ := by
  rw [prodGramMatrix, map_kroneckerPi]
  simp only [prodGramMatrix, gramMatrix_map]

/-- **Factorization of the multi-place Gram matrix**: `G = ιᵀ * ι`. -/
theorem prodGramMatrix_eq_transpose_mul_self [DecidableEq Φ] (μ : Φ → YoungDiagram) :
    prodGramMatrix R N μ = (prodTensorEmbedding R N μ)ᵀ * prodTensorEmbedding R N μ := by
  simp only [prodGramMatrix, prodTensorEmbedding, transpose_kroneckerPi, ← kroneckerPi_mul,
    gramMatrix_def]

/-- The multi-place Gram matrix is symmetric. -/
theorem isSymm_prodGramMatrix (μ : Φ → YoungDiagram) : (prodGramMatrix R N μ).IsSymm := by
  simp only [Matrix.IsSymm, prodGramMatrix, transpose_kroneckerPi, transpose_gramMatrix]

/-- Transpose of `prodGramMatrix` is itself. -/
@[simp]
theorem transpose_prodGramMatrix (μ : Φ → YoungDiagram) :
    (prodGramMatrix R N μ)ᵀ = prodGramMatrix R N μ :=
  isSymm_prodGramMatrix μ

/-- **The multi-place Gram matrix is positive definite** over every commutative star ring with a
translation-invariant partial order in which `0 < star x * x` for every nonzero `x`. -/
theorem posDef_prodGramMatrix [PartialOrder R] [StarRing R]
    [IsOrderedAddMonoid R] (μ : Φ → YoungDiagram) (h : ∀ x : R, x ≠ 0 → 0 < star x * x) :
    (prodGramMatrix R N μ).PosDef := by
  classical
  rw [prodGramMatrix_eq_transpose_mul_self, ← conjTranspose_prodTensorEmbedding]
  exact PosDef.conjTranspose_mul_self_of_star_mul_self_pos h _
    (prodTensorEmbedding_mulVec_injective μ)

/-- **Transpose adjointness for the multi-place Gram matrix**:
`G * S(g) = S(gᵀ)ᵀ * G` for every family of rectangular matrices `g`. -/
theorem prodGramMatrix_mul_kroneckerPi_schurMatrix [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodGramMatrix R N' μ * kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)) =
      (kroneckerPi fun τ ↦ schurMatrix (μ τ) (g τ)ᵀ)ᵀ * prodGramMatrix R N μ := by
  simp only [prodGramMatrix, transpose_kroneckerPi, ← kroneckerPi_mul, gramMatrix_mul_schurMatrix]

/-- The multi-place Weyl kernel `K(x, y)`, defined as the product over `τ` of the one-place Weyl
kernels `weylKernel (μ τ) (hμ τ) (x τ) (y τ)`. -/
noncomputable def prodWeylKernel {n : Φ → ℕ} (μ : Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (x y : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) : R :=
  ∏ τ : Φ, weylKernel (μ τ) (hμ τ) (x τ) (y τ)

/-- Defining formula for `prodWeylKernel`. -/
theorem prodWeylKernel_def {n : Φ → ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (x y : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    prodWeylKernel μ hμ x y = ∏ τ : Φ, weylKernel (μ τ) (hμ τ) (x τ) (y τ) := by
  rw [prodWeylKernel]

/-- Base change of `prodWeylKernel` along any ring homomorphism `φ : R →+* S`. -/
theorem prodWeylKernel_map {S : Type*} [CommRing S] (φ : R →+* S) {n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (x y : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    φ (prodWeylKernel μ hμ x y) =
      prodWeylKernel μ hμ (fun τ ↦ (x τ).map φ) (fun τ ↦ (y τ).map φ) := by
  simp only [prodWeylKernel, map_prod, weylKernel_map]

/-- **The multi-place Gram matrix expands the multi-place Weyl kernel**:
`K(x, y) = ev_x ⬝ᵥ (G *ᵥ ev_y)` whenever each `μ τ` has at most `n τ` rows. -/
theorem prodWeylKernel_eq_dotProduct_prodGramMatrix_mulVec [DecidableEq Φ] {n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (x y : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    prodWeylKernel μ hμ x y =
      (fun T ↦ ∏ τ : Φ, evalVector (μ τ) (hμ τ) (x τ) (T τ)) ⬝ᵥ
        (prodGramMatrix R N μ *ᵥ fun T ↦ ∏ τ : Φ, evalVector (μ τ) (hμ τ) (y τ) (T τ)) := by
  rw [prodGramMatrix, prod_dotProduct_kroneckerPi_mulVec_prod, prodWeylKernel]
  exact Finset.prod_congr rfl fun τ _ ↦
    weylKernel_eq_dotProduct_gramMatrix_mulVec (hμ τ) (x τ) (y τ)

end DualWeylModule

end TauCeti
