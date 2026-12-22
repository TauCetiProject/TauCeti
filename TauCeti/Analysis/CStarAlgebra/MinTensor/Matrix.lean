/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Matrix.Tensor
public import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Basic
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Product
public import TauCeti.Analysis.CStarAlgebra.MinTensor.ProductState

/-!
# Minimal tensor products with full matrix algebras

The algebraic identification `M_n(ℂ) ⊗[ℂ] A ≃ M_n(A)` extends to the minimal tensor
product. Under this identification, a star homomorphism on the right factor acts entrywise.

For two matrix algebras the identification becomes `M_m(ℂ) ⊗min M_n(ℂ) ≃ M_{m × n}(ℂ)`, which sends
an elementary tensor to the Kronecker product. It carries the product `tr_m ⊗ tr_n` of the
normalized traces to the normalized trace `tr_{m × n}`. For `M_k` and `M_l` it is reindexed to
`M_k ⊗min M_l ≃ M_{kl}`.

## Main definitions

* `TauCeti.MinTensorProduct.cstarMatrixEquiv`: the isomorphism `M_n(ℂ) ⊗min A ≃ M_n(A)`.
* `TauCeti.MinTensorProduct.kroneckerEquiv`: the isomorphism `M_m(ℂ) ⊗min M_n(ℂ) ≃ M_{m × n}(ℂ)`.
* `TauCeti.MinTensorProduct.finKroneckerEquiv`: the isomorphism `M_k ⊗min M_l ≃ M_{kl}`.

## Main results

* `TauCeti.MinTensorProduct.cstarMatrixEquiv_map`: a map on the right factor acts entrywise.
* `TauCeti.MinTensorProduct.kroneckerEquiv_of_tmul`: `kroneckerEquiv` on an elementary tensor is
  the Kronecker product.
* `TauCeti.MinTensorProduct.normalizedTrace_kroneckerEquiv`: `tr_{m × n}` is `tr_m ⊗ tr_n`.
* `CStarMatrix.norm_kronecker`: `‖x ⊗ y‖ = ‖x‖ ‖y‖` for the operator norm.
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

variable [PartialOrder (MinTensorProduct (CStarMatrix m m ℂ) (CStarMatrix n n ℂ))]
  [StarOrderedRing (MinTensorProduct (CStarMatrix m m ℂ) (CStarMatrix n n ℂ))]

/-- `tr_m ⊗ tr_n` is `tr_{m × n}` under `M_m(ℂ) ⊗min M_n(ℂ) ≃ M_{m × n}(ℂ)`. -/
theorem normalizedTrace_kroneckerEquiv
    (u : MinTensorProduct (CStarMatrix m m ℂ) (CStarMatrix n n ℂ)) :
    CStarMatrix.normalizedTrace (kroneckerEquiv m n u) =
      productFunctional CStarMatrix.normalizedTrace CStarMatrix.normalizedTrace u := by
  let φ : MinTensorProduct (CStarMatrix m m ℂ) (CStarMatrix n n ℂ) →CP
      CStarMatrix (m × n) (m × n) ℂ :=
    .ofClass (kroneckerEquiv m n).toNonUnitalStarAlgHom
  have hφ (v) : φ v = kroneckerEquiv m n v := StarAlgEquiv.toNonUnitalStarAlgHom_apply _ _
  have h : CStarMatrix.normalizedTrace.comp (.ofClass φ) =
      productFunctional (CStarMatrix.normalizedTrace (n := m))
        (CStarMatrix.normalizedTrace (n := n)) :=
    eq_productFunctional fun x y ↦ by simp [hφ]
  simpa [hφ] using DFunLike.congr_fun h u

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

/-- `finKroneckerEquiv` sends an elementary tensor to the reindexed Kronecker product. -/
theorem finKroneckerEquiv_of_tmul (x : CStarMatrix (Fin k) (Fin k) ℂ)
    (y : CStarMatrix (Fin l) (Fin l) ℂ) :
    finKroneckerEquiv k l (of _ (x ⊗ₜ y)) = CStarMatrix.reindexₐ ℂ ℂ finProdFinEquiv
      (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm x ⊗ₖ CStarMatrix.ofMatrix.symm y)) := by
  rw [finKroneckerEquiv, StarAlgEquiv.trans_apply, kroneckerEquiv_of_tmul]

/-- `‖x ⊗ y‖₂ = ‖x‖₂ ‖y‖₂` for the normalized 2-norms of `M_k`, `M_l` and `M_{kl}`. -/
theorem normalizedTwoNorm_finKroneckerEquiv_of_tmul (x : CStarMatrix (Fin k) (Fin k) ℂ)
    (y : CStarMatrix (Fin l) (Fin l) ℂ) :
    CStarMatrix.normalizedTwoNorm (finKroneckerEquiv k l (of _ (x ⊗ₜ y))) =
      CStarMatrix.normalizedTwoNorm x * CStarMatrix.normalizedTwoNorm y := by
  rw [finKroneckerEquiv_of_tmul, CStarMatrix.normalizedTwoNorm_reindexₐ,
    CStarMatrix.normalizedTwoNorm_kronecker]

variable [PartialOrder
    (MinTensorProduct (CStarMatrix (Fin k) (Fin k) ℂ) (CStarMatrix (Fin l) (Fin l) ℂ))]
  [StarOrderedRing
    (MinTensorProduct (CStarMatrix (Fin k) (Fin k) ℂ) (CStarMatrix (Fin l) (Fin l) ℂ))]

/-- `tr_k ⊗ tr_l` is `tr_{kl}` under `M_k ⊗min M_l ≃ M_{kl}`. -/
@[simp]
theorem normalizedTrace_finKroneckerEquiv
    (u : MinTensorProduct (CStarMatrix (Fin k) (Fin k) ℂ) (CStarMatrix (Fin l) (Fin l) ℂ)) :
    CStarMatrix.normalizedTrace (finKroneckerEquiv k l u) =
      productFunctional CStarMatrix.normalizedTrace CStarMatrix.normalizedTrace u := by
  rw [finKroneckerEquiv, StarAlgEquiv.trans_apply, CStarMatrix.normalizedTrace_reindexₐ,
    normalizedTrace_kroneckerEquiv]

end FinKronecker

end TauCeti.MinTensorProduct

namespace CStarMatrix

open TauCeti TauCeti.MinTensorProduct
open scoped Kronecker

/-- `‖x ⊗ y‖ = ‖x‖ ‖y‖` for the operator norm of the Kronecker product of matrices. -/
theorem norm_kronecker {m n : Type*} [Fintype m] [Fintype n]
    (x : CStarMatrix m m ℂ) (y : CStarMatrix n n ℂ) :
    ‖ofMatrix (ofMatrix.symm x ⊗ₖ ofMatrix.symm y)‖ = ‖x‖ * ‖y‖ := by
  classical
  rw [← kroneckerEquiv_of_tmul, StarAlgEquiv.norm_map, norm_of_tmul]

end CStarMatrix
