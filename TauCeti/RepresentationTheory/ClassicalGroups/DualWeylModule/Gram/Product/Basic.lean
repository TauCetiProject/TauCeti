/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Tensor.Product
import Mathlib.Analysis.Complex.Basic
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.Kronecker.TensorCoordinates
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Multi-place Gram matrices and Weyl kernels for dual Weyl modules

Let `Φ` be a finite index type (of places), `N, N' : Φ → ℕ`, and `μ : Φ → YoungDiagram`. Taking
the Kronecker product `Matrix.kroneckerPi` of the one-place Gram matrices
`TauCeti.DualWeylModule.gramMatrix` yields the multi-place Gram matrix `prodGramMatrix`, together
with the multi-place Weyl kernel `prodWeylKernel`.

This lifts the integral Gram matrix theory of `DualWeylModule.Gram.Basic` to arbitrary finite
families of places: base change, the factorization `G = ιᵀ * ι` via `prodTensorEmbedding`,
symmetry, positive definiteness over ordered star rings, transpose adjointness
`G * S(g) = S(gᵀ)ᵀ * G`, and the kernel expansion `K(x, y) = ev_x ⬝ᵥ (G *ᵥ ev_y)`.

## Main definitions

* `TauCeti.DualWeylModule.prodGramMatrix`: Kronecker product of the one-place Gram matrices
  `gramMatrix R (N τ) (μ τ)`.
* `TauCeti.DualWeylModule.prodWeylKernel`: product over `τ` of the one-place Weyl kernels
  `weylKernel (μ τ) (hμ τ) (x τ) (y τ)`.

## Main results

* `TauCeti.DualWeylModule.prodGramMatrix_def`,
  `TauCeti.DualWeylModule.prodGramMatrix_apply`,
  `TauCeti.DualWeylModule.prodGramMatrix_bot`,
  `TauCeti.DualWeylModule.prodGramMatrix_map`,
  `TauCeti.DualWeylModule.prodGramMatrix_apply_mem`,
  `TauCeti.DualWeylModule.algebraMap_prodGramMatrix_mem`,
  `TauCeti.DualWeylModule.prodGramMatrix_unique`,
  `TauCeti.DualWeylModule.prodGramMatrix_eq_transpose_mul_self`,
  `TauCeti.DualWeylModule.isSymm_prodGramMatrix`,
  `TauCeti.DualWeylModule.transpose_prodGramMatrix`,
  `TauCeti.DualWeylModule.posDef_prodGramMatrix`,
  `TauCeti.DualWeylModule.posDef_prodGramMatrix_complex`, and
  `TauCeti.DualWeylModule.posDef_map_prodGramMatrix`: entry formula, the empty shape, base change,
  integrality of the entries, the case of a single place, factorization `G = ιᵀ * ι`, symmetry,
  and positive definiteness over any commutative star ring with translation-invariant partial
  order satisfying `0 < star x * x` for `x ≠ 0`, in particular over `ℂ` (also for the rational
  matrix mapped to `ℂ`).
* `TauCeti.DualWeylModule.prodGramMatrix_eq_submatrix`: columns of full height do not change the
  Gram matrix.
* `TauCeti.DualWeylModule.kroneckerPi_schurMatrix_unique`: over a single place, the Kronecker
  product of Schur matrices is the one-place Schur matrix, reindexed.
* `TauCeti.DualWeylModule.prodGramMatrix_mul_kroneckerPi_schurMatrix`: transpose adjointness
  `G * S(g) = S(gᵀ)ᵀ * G` for rectangular families `g`.
* `TauCeti.DualWeylModule.prodWeylKernel_def`,
  `TauCeti.DualWeylModule.prodWeylKernel_map`,
  `TauCeti.DualWeylModule.prodWeylKernel_eq_dotProduct_prodGramMatrix_mulVec`,
  `TauCeti.DualWeylModule.span_range_prodEvalVector_map_eq_top`,
  `TauCeti.DualWeylModule.span_range_algebraMap_prodEvalVector_eq_top`, and
  `TauCeti.DualWeylModule.prodGramMatrix_eq_iff`: defining formula, base change, kernel expansion
  `K(x, y) = ev_x ⬝ᵥ (G *ᵥ ev_y)`, spanning by product evaluation vectors, and uniqueness of
  `prodGramMatrix` over infinite integral domains.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., AMS (2003).
* R. Goodman and N. R. Wallach, *Symmetry, Representations, and Invariants*, Springer (2009),
  ch. 5.
* K. Akin, D. A. Buchsbaum, and J. Weyman, *Schur functors and Schur complexes*, Adv. Math.
  **44** (1982), 207–278.

Adapted from `src/Lib/GLn/SchurModule/Basic.lean`
(`New.sum_weylGram_smul_eq_weylKernel_of_exists`) and `src/Lib/GLn/SchurModule/WeylKernel.lean`
(`New.fillingMatrix_transpose_mul_self`, `New.weylGram_isSymm`, `New.weylGramOver_posDef`,
`New.weylGramOver_mul_schur`) in `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ]
variable {N N' : Φ → ℕ}

variable (R N) in
/-- The multi-place Gram matrix `G`, defined as the Kronecker product of the one-place Gram
matrices `gramMatrix R (N τ) (μ τ)`. -/
noncomputable def prodGramMatrix (μ : Φ → YoungDiagram) :
    Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R :=
  kroneckerPi fun τ ↦ gramMatrix R (N τ) (μ τ)

/-- Defining formula for `prodGramMatrix`. -/
theorem prodGramMatrix_def (μ : Φ → YoungDiagram) :
    prodGramMatrix R N μ = kroneckerPi fun τ ↦ gramMatrix R (N τ) (μ τ) :=
  (rfl)

/-- Entry formula for `prodGramMatrix`. -/
@[simp]
theorem prodGramMatrix_apply (μ : Φ → YoungDiagram)
    (T U : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    prodGramMatrix R N μ T U = ∏ τ : Φ, gramMatrix R (N τ) (μ τ) (T τ) (U τ) :=
  kroneckerPi_apply _ T U

variable (R N) in
/-- The multi-place Gram matrix of the empty shape at every place is the `1 × 1` identity matrix. -/
@[simp]
theorem prodGramMatrix_bot : prodGramMatrix R N (fun _ ↦ ⊥) = 1 := by
  simp only [prodGramMatrix_def, gramMatrix_bot, kroneckerPi_one]

/-- Base change of `prodGramMatrix` along any ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem prodGramMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) (μ : Φ → YoungDiagram) :
    (prodGramMatrix R N μ).map φ = prodGramMatrix S N μ := by
  rw [prodGramMatrix, map_kroneckerPi]
  simp only [prodGramMatrix, gramMatrix_map]

/-- The entries of `prodGramMatrix` lie in every subring of `R`. -/
theorem prodGramMatrix_apply_mem {S : Type*} [SetLike S R] [SubringClass S R] (s : S)
    (μ : Φ → YoungDiagram) (T U : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    prodGramMatrix R N μ T U ∈ s := by
  rw [← prodGramMatrix_map (Int.castRingHom R), map_apply, eq_intCast]
  exact intCast_mem s _

/-- The entries of the rational `prodGramMatrix`, mapped to a `ℚ`-algebra, lie in every subring. -/
theorem algebraMap_prodGramMatrix_mem {A S : Type*} [CommRing A] [Algebra ℚ A] [SetLike S A]
    [SubringClass S A] (s : S) (μ : Φ → YoungDiagram) (T U : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    algebraMap ℚ A (prodGramMatrix ℚ N μ T U) ∈ s := by
  rw [← map_apply (f := algebraMap ℚ A), prodGramMatrix_map]
  exact prodGramMatrix_apply_mem s μ T U

/-- Over a single place, `prodGramMatrix` is the one-place Gram matrix, reindexed along
`Equiv.piUnique`. -/
theorem prodGramMatrix_unique [Unique Φ] (μ : Φ → YoungDiagram) :
    prodGramMatrix R N μ = (gramMatrix R (N default) (μ default)).submatrix
      (Equiv.piUnique fun τ ↦ BoundedSSYT (N τ) (μ τ))
      (Equiv.piUnique fun τ ↦ BoundedSSYT (N τ) (μ τ)) :=
  kroneckerPi_unique _

/-- **Full columns of the multi-place Gram matrix.** If each `ν τ` is `μ τ` with `d τ` columns of
the full height `N τ` prepended, both with at most `N τ` rows, then the Gram matrix for `ν` is that
for `μ`, the tableaux being matched by deleting the full columns. -/
theorem prodGramMatrix_eq_submatrix {d : Φ → ℕ} {μ ν : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ, ∀ i < N τ, (ν τ).rowLen i = (μ τ).rowLen i + d τ) :
    prodGramMatrix R N ν = (prodGramMatrix R N μ).submatrix
      (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ))
      (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)) := by
  ext T U
  simp only [prodGramMatrix_apply, submatrix_apply]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [gramMatrix_eq_submatrix (hμ τ) (hν τ) (h τ)]
  simp

/-- Over a single place, the Kronecker product of the Schur matrices `schurMatrix (μ τ) (z τ)` is
the one-place Schur matrix of `z default`, reindexed along `Equiv.piUnique`. -/
theorem kroneckerPi_schurMatrix_unique [Unique Φ] (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    (kroneckerPi fun τ ↦ schurMatrix (μ τ) (z τ)) =
      (schurMatrix (μ default) (z default)).submatrix
        (Equiv.piUnique fun τ ↦ BoundedSSYT (N' τ) (μ τ))
        (Equiv.piUnique fun τ ↦ BoundedSSYT (N τ) (μ τ)) :=
  kroneckerPi_unique _

/-- **Factorization of the multi-place Gram matrix**: `G = ιᵀ * ι`. -/
theorem prodGramMatrix_eq_transpose_mul_self [DecidableEq Φ] (μ : Φ → YoungDiagram) :
    prodGramMatrix R N μ = (prodTensorEmbedding R N μ)ᵀ * prodTensorEmbedding R N μ := by
  ext T U
  simp only [prodGramMatrix_apply, gramMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
    prodTensorEmbedding_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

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

/-- **The multi-place Gram matrix is positive definite over `ℂ`.** -/
theorem posDef_prodGramMatrix_complex (μ : Φ → YoungDiagram) :
    (prodGramMatrix ℂ N μ).PosDef :=
  posDef_prodGramMatrix μ fun _ hx ↦ star_mul_self_pos (isRegular_iff_ne_zero.mpr hx)

/-- The rational `prodGramMatrix`, mapped to `ℂ`, is positive definite. -/
theorem posDef_map_prodGramMatrix (μ : Φ → YoungDiagram) :
    ((prodGramMatrix ℚ N μ).map (algebraMap ℚ ℂ)).PosDef := by
  rw [prodGramMatrix_map]
  exact posDef_prodGramMatrix_complex μ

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
@[simp]
theorem prodWeylKernel_map {S : Type*} [CommRing S] (φ : R →+* S) {n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (x y : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    prodWeylKernel μ hμ (fun τ ↦ (x τ).map φ) (fun τ ↦ (y τ).map φ) =
      φ (prodWeylKernel μ hμ x y) := by
  simp only [prodWeylKernel, map_prod, weylKernel_map]

/-- **The multi-place Gram matrix expands the multi-place Weyl kernel**:
`K(x, y) = ev_x ⬝ᵥ (G *ᵥ ev_y)` whenever each `μ τ` has at most `n τ` rows. -/
theorem prodWeylKernel_eq_dotProduct_prodGramMatrix_mulVec [DecidableEq Φ] {n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (x y : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    prodWeylKernel μ hμ x y =
      prodEvalVector μ hμ x ⬝ᵥ (prodGramMatrix R N μ *ᵥ prodEvalVector μ hμ y) := by
  rw [prodGramMatrix, prodEvalVector_def, prodEvalVector_def,
    prod_dotProduct_kroneckerPi_mulVec_prod, prodWeylKernel]
  exact Finset.prod_congr rfl fun τ _ ↦
    weylKernel_eq_dotProduct_gramMatrix_mulVec (hμ τ) (x τ) (y τ)

/-- For a ring homomorphism `φ : R →+* K` into a field with infinite image, the product evaluation
vectors `prodEvalVector μ hμ (x.map φ)` at the images of families of `R`-valued matrices span
`(∀ τ, BoundedSSYT (N τ) (μ τ)) → K`, whenever each `μ τ` has at most `n τ` rows. -/
theorem span_range_prodEvalVector_map_eq_top {K : Type*} [Field K] {n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) (φ : R →+* K)
    (hφ : (Set.range φ).Infinite) :
    Submodule.span K (Set.range fun x : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R ↦
      prodEvalVector μ hμ fun τ ↦ (x τ).map φ) = ⊤ := by
  simpa only [prodEvalVector_def] using span_range_prod_coordinates_eq_top
    (fun τ (x : Matrix (Fin (N τ)) (Fin (n τ)) R) ↦ evalVector (μ τ) (hμ τ) (x.map φ))
    fun τ ↦ span_range_evalVector_map_eq_top (hμ τ) φ hφ

/-- Over the fraction field of an infinite integral domain `R`, the images of the product evaluation
vectors `prodEvalVector μ hμ x` span `(∀ τ, BoundedSSYT (N τ) (μ τ)) → FractionRing R`, whenever
each `μ τ` has at most `n τ` rows. -/
theorem span_range_algebraMap_prodEvalVector_eq_top [IsDomain R] [Infinite R] {n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) :
    Submodule.span (FractionRing R) (Set.range fun
        x : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R ↦
        algebraMap R (FractionRing R) ∘ prodEvalVector μ hμ x) = ⊤ := by
  simpa only [prodEvalVector_map] using span_range_prodEvalVector_map_eq_top (N := N) μ hμ _
    (Set.infinite_range_of_injective (IsFractionRing.injective R (FractionRing R)))

/-- **Uniqueness of the multi-place Gram matrix.** Over an infinite integral domain, for instance
`ℤ`, `prodGramMatrix R N μ` is the unique matrix `A` satisfying
`prodWeylKernel μ hμ x y = prodEvalVector μ hμ x ⬝ᵥ (A *ᵥ prodEvalVector μ hμ y)` for all families
of matrices `x, y`, whenever each `μ τ` has at most `n τ` rows. -/
theorem prodGramMatrix_eq_iff [DecidableEq Φ] [IsDomain R] [Infinite R] {n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    {A : Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R} :
    prodGramMatrix R N μ = A ↔
      ∀ x y : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R,
        prodWeylKernel μ hμ x y = prodEvalVector μ hμ x ⬝ᵥ (A *ᵥ prodEvalVector μ hμ y) := by
  refine ⟨fun h x y ↦ h ▸ prodWeylKernel_eq_dotProduct_prodGramMatrix_mulVec μ hμ x y, fun h ↦ ?_⟩
  exact Matrix.eq_of_dotProduct_mulVec_eq_of_span_range_comp (IsFractionRing.injective R _)
    (span_range_algebraMap_prodEvalVector_eq_top μ hμ) fun x y ↦ by
      rw [← prodWeylKernel_eq_dotProduct_prodGramMatrix_mulVec μ hμ x y, h x y]

end DualWeylModule

end TauCeti
