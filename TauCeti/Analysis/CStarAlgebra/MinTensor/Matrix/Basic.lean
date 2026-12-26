/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Matrix.Tensor
public import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Basic
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Product

/-!
# Minimal tensor products with full matrix algebras

The algebraic identification `M_n(ℂ) ⊗[ℂ] A ≃ M_n(A)` extends to the minimal tensor
product. Under this identification, a star homomorphism on the right factor acts entrywise.

For two matrix algebras the identification becomes `M_m(ℂ) ⊗min M_n(ℂ) ≃ M_{m × n}(ℂ)`, which sends
an elementary tensor to the Kronecker product. For `M_k` and `M_l` it is reindexed to
`M_k ⊗min M_l ≃ M_{kl}`. That it carries the product `tr_m ⊗ tr_n` of the normalized traces to
`tr_{m × n}` is `TauCeti.MinTensorProduct.normalizedTrace_kroneckerEquiv` in
`TauCeti.Analysis.CStarAlgebra.MinTensor.ProductState`.

## Main definitions

* `TauCeti.MinTensorProduct.cstarMatrixEquiv`: the isomorphism `M_n(ℂ) ⊗min A ≃ M_n(A)`.
* `TauCeti.MinTensorProduct.kroneckerEquiv`: the isomorphism `M_m(ℂ) ⊗min M_n(ℂ) ≃ M_{m × n}(ℂ)`.
* `TauCeti.MinTensorProduct.finKroneckerEquiv`: the isomorphism `M_k ⊗min M_l ≃ M_{kl}`.

## Main results

* `TauCeti.MinTensorProduct.cstarMatrixEquiv_map`: a map on the right factor acts entrywise.
* `TauCeti.MinTensorProduct.kroneckerEquiv_of_tmul`: `kroneckerEquiv` on an elementary tensor is
  the Kronecker product.
* `TauCeti.MinTensorProduct.normalizedTwoNorm_kroneckerEquiv_of_tmul`:
  `‖x ⊗ y‖₂ = ‖x‖₂ ‖y‖₂` under `M_m ⊗min M_n ≃ M_{m × n}`; the reindexed form
  `TauCeti.MinTensorProduct.normalizedTwoNorm_finKroneckerEquiv_of_tmul` is for
  `M_k ⊗min M_l ≃ M_{kl}`.
* `CStarMatrix.norm_kronecker`: `‖x ⊗ y‖ = ‖x‖ ‖y‖` for the operator norm; the `simp` form
  `CStarMatrix.norm_ofMatrix_kronecker` takes `Matrix` arguments.
-/

public section

noncomputable section

open TensorProduct
open scoped CStarAlgebra ComplexOrder

namespace TauCeti.MinTensorProduct

open CStarTensorProduct

variable (n : Type*) [Fintype n] [DecidableEq n]
variable (A : Type*) [NonUnitalCStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]

/-- The minimal tensor product `M_n(ℂ) ⊗min A` is naturally isomorphic to `M_n(A)`. -/
def cstarMatrixEquiv : MinTensorProduct (CStarMatrix n n ℂ) A ≃⋆ₐ[ℂ] CStarMatrix n n A :=
  let f := (cstarMatrixTensorEquiv n A).toNonUnitalStarAlgHom
  have hn : ∀ x, ‖f x‖ = minCStarTensorNorm (CStarMatrix n n ℂ) A x :=
    fun x ↦ by
      rw [minCStarTensorNorm_apply, minTensorNorm_eq_norm_of_bijective (Φ := f)
        (cstarMatrixTensorEquiv n A).bijective]
  .ofBijective (extend f fun x ↦ (hn x).le)
    ⟨extend_injective f hn,
      extend_surjective f _ (cstarMatrixTensorEquiv n A).surjective.denseRange⟩

variable {n A}

/-- The completed matrix identification agrees with the algebraic identification. -/
@[simp]
theorem cstarMatrixEquiv_of (x : CStarMatrix n n ℂ ⊗[ℂ] A) :
    cstarMatrixEquiv n A (of (minCStarTensorNorm (CStarMatrix n n ℂ) A) x) =
      cstarMatrixTensorEquiv n A x := by
  exact extend_of (cstarMatrixTensorEquiv n A).toNonUnitalStarAlgHom _ x

/-- A map on the right factor acts entrywise on the corresponding matrices. -/
theorem cstarMatrixEquiv_map {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : A →⋆ₙₐ[ℂ] B)
    (x : MinTensorProduct (CStarMatrix n n ℂ) A) :
    cstarMatrixEquiv n B (map (NonUnitalStarAlgHom.id ℂ (CStarMatrix n n ℂ)) f x) =
      CStarMatrix.mapₙₐ f (cstarMatrixEquiv n A x) := by
  let left := (cstarMatrixEquiv n B).toNonUnitalStarAlgHom.comp (map (.id ℂ _) f)
  let right := (CStarMatrix.mapₙₐ f).comp (cstarMatrixEquiv n A).toNonUnitalStarAlgHom
  have h : left = right := by
    apply starAlgHom_ext
    intro m a
    ext i j
    simp only [left, right, NonUnitalStarAlgHom.comp_apply, map_of_tmul,
      StarAlgEquiv.toNonUnitalStarAlgHom_apply, cstarMatrixEquiv_of, CStarMatrix.mapₙₐ_apply,
      CStarMatrix.mapₗ_apply, CStarMatrix.map_apply, LinearMap.coe_ofClass,
      NonUnitalStarAlgHom.coe_id, id_eq, cstarMatrixTensorEquiv_apply_tmul, map_smul]
  simpa only [left, right, NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply]
    using DFunLike.congr_fun h x

section Kronecker

open scoped Kronecker

variable (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n]

/-- The minimal tensor product `M_m(ℂ) ⊗min M_n(ℂ)` is the matrix algebra `M_{m × n}(ℂ)`. -/
def kroneckerEquiv :
    MinTensorProduct (CStarMatrix m m ℂ) (CStarMatrix n n ℂ) ≃⋆ₐ[ℂ]
      CStarMatrix (m × n) (m × n) ℂ :=
  (cstarMatrixEquiv m (CStarMatrix n n ℂ)).trans (CStarMatrix.compStarAlgEquiv ℂ m n ℂ)

variable {m n}

/-- `kroneckerEquiv` sends an elementary tensor to the Kronecker product. -/
@[simp]
theorem kroneckerEquiv_of_tmul (x : CStarMatrix m m ℂ) (y : CStarMatrix n n ℂ) :
    kroneckerEquiv m n (of _ (x ⊗ₜ y)) =
      CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm x ⊗ₖ CStarMatrix.ofMatrix.symm y) := by
  ext i j
  rw [kroneckerEquiv, StarAlgEquiv.trans_apply, cstarMatrixEquiv_of,
    CStarMatrix.compStarAlgEquiv_apply, cstarMatrixTensorEquiv_apply_tmul]
  simp only [CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.ofMatrix_apply,
    Matrix.kroneckerMap_apply, CStarMatrix.ofMatrix_symm_apply]

/-- `‖x ⊗ y‖₂ = ‖x‖₂ ‖y‖₂` for the normalized 2-norms of `M_m`, `M_n` and `M_{m × n}`. -/
theorem normalizedTwoNorm_kroneckerEquiv_of_tmul (x : CStarMatrix m m ℂ)
    (y : CStarMatrix n n ℂ) :
    CStarMatrix.normalizedTwoNorm (kroneckerEquiv m n (of _ (x ⊗ₜ y))) =
      CStarMatrix.normalizedTwoNorm x * CStarMatrix.normalizedTwoNorm y := by
  rw [kroneckerEquiv_of_tmul, CStarMatrix.normalizedTwoNorm_kronecker]

end Kronecker

section FinKronecker

open scoped Kronecker

variable (k l : ℕ)

/-- The identification `M_k ⊗min M_l ≃ M_{kl}`: `kroneckerEquiv`, reindexed along
`Fin k × Fin l ≃ Fin (k * l)`. -/
def finKroneckerEquiv :
    MinTensorProduct (CStarMatrix (Fin k) (Fin k) ℂ) (CStarMatrix (Fin l) (Fin l) ℂ) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (k * l)) (Fin (k * l)) ℂ :=
  (kroneckerEquiv (Fin k) (Fin l)).trans (CStarMatrix.reindexₐ ℂ ℂ finProdFinEquiv)

variable {k l}

/-- `finKroneckerEquiv` is `kroneckerEquiv` followed by the reindexing along
`Fin k × Fin l ≃ Fin (k * l)`. -/
theorem finKroneckerEquiv_apply
    (u : MinTensorProduct (CStarMatrix (Fin k) (Fin k) ℂ) (CStarMatrix (Fin l) (Fin l) ℂ)) :
    finKroneckerEquiv k l u =
      CStarMatrix.reindexₐ ℂ ℂ finProdFinEquiv (kroneckerEquiv (Fin k) (Fin l) u) := by
  rw [finKroneckerEquiv, StarAlgEquiv.trans_apply]

/-- `finKroneckerEquiv` sends an elementary tensor to the reindexed Kronecker product. -/
@[simp]
theorem finKroneckerEquiv_of_tmul (x : CStarMatrix (Fin k) (Fin k) ℂ)
    (y : CStarMatrix (Fin l) (Fin l) ℂ) :
    finKroneckerEquiv k l (of _ (x ⊗ₜ y)) = CStarMatrix.reindexₐ ℂ ℂ finProdFinEquiv
      (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm x ⊗ₖ CStarMatrix.ofMatrix.symm y)) := by
  rw [finKroneckerEquiv_apply, kroneckerEquiv_of_tmul]

/-- `‖x ⊗ y‖₂ = ‖x‖₂ ‖y‖₂` for the normalized 2-norms of `M_k`, `M_l` and `M_{kl}`. -/
theorem normalizedTwoNorm_finKroneckerEquiv_of_tmul (x : CStarMatrix (Fin k) (Fin k) ℂ)
    (y : CStarMatrix (Fin l) (Fin l) ℂ) :
    CStarMatrix.normalizedTwoNorm (finKroneckerEquiv k l (of _ (x ⊗ₜ y))) =
      CStarMatrix.normalizedTwoNorm x * CStarMatrix.normalizedTwoNorm y := by
  rw [finKroneckerEquiv_apply, CStarMatrix.normalizedTwoNorm_reindexₐ,
    normalizedTwoNorm_kroneckerEquiv_of_tmul]

end FinKronecker

end TauCeti.MinTensorProduct

namespace CStarMatrix

open TauCeti TauCeti.MinTensorProduct
open scoped Kronecker

/-- `‖A ⊗ B‖ = ‖A‖ ‖B‖` for the operator norm of the Kronecker product of matrices. -/
@[simp]
theorem norm_ofMatrix_kronecker {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    ‖ofMatrix (A ⊗ₖ B)‖ = ‖ofMatrix A‖ * ‖ofMatrix B‖ := by
  classical
  have h := kroneckerEquiv_of_tmul (ofMatrix A) (ofMatrix B)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  rw [← h, StarAlgEquiv.norm_map, norm_of_tmul]

/-- `‖x ⊗ y‖ = ‖x‖ ‖y‖` for the operator norm of the Kronecker product of `x ∈ M_m` and
`y ∈ M_n`. -/
theorem norm_kronecker {m n : Type*} [Fintype m] [Fintype n]
    (x : CStarMatrix m m ℂ) (y : CStarMatrix n n ℂ) :
    ‖ofMatrix (ofMatrix.symm x ⊗ₖ ofMatrix.symm y)‖ = ‖x‖ * ‖y‖ := by
  rw [norm_ofMatrix_kronecker, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end CStarMatrix
