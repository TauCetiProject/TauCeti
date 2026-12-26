/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.ZPow
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylCharacter.Product
import TauCeti.Topology.Algebra.Group.Units

/-!
# Multi-place Schur matrices and product-group representations

Let `Φ` be a finite index type (of places), `N, N' : Φ → ℕ`, and `μ : Φ → YoungDiagram`. Taking
the Kronecker product `Matrix.kroneckerPi` of the one-place Schur matrices
`TauCeti.DualWeylModule.schurMatrix (μ τ) (z τ)` yields the multi-place Schur matrix
`TauCeti.DualWeylModule.prodSchurMatrix μ z` and, for `N' = N` and determinant exponents
`e : Φ → ℤ`, the product-group representation `TauCeti.DualWeylModule.prodSchurRep μ e` from
`∀ τ, GL (Fin (N τ)) R` to `GL (∀ τ, BoundedSSYT (N τ) (μ τ)) R`.

This supplies the actual product-group representation object whose character is
`TauCeti.DualWeylModule.prodSchurChar` (in `DualWeylModule.WeylCharacter.Product`), establishing
base change, multiplicativity, homogeneity, the diagonal action, and the untwisted diagonal
alternant identity for `prodSchurMatrix`, and identifying `Matrix.trace (prodSchurRep μ e g)` with
`prodSchurChar` (combining directly with `prodSchurChar_mul_prod_det_of_isRoot_charpoly`).

## Main definitions

* `TauCeti.DualWeylModule.prodSchurMatrix`: the multi-place Schur matrix
  `Matrix.kroneckerPi (fun τ ↦ schurMatrix (μ τ) (z τ))`.
* `TauCeti.DualWeylModule.prodSchurRep`: the product-group representation
  `g ↦ (∏ τ, det (g τ) ^ e τ) • prodSchurMatrix μ g` as a group homomorphism
  `(∀ τ, GL (Fin (N τ)) R) →* GL (∀ τ, BoundedSSYT (N τ) (μ τ)) R`.
* `TauCeti.DualWeylModule.combineCoordEquiv`: the coordinates of a family of diagrams that is `ν`
  on the indices with `P` and `μ` elsewhere are pairs of coordinates of `ν` and of `μ`.

## Main results

* `TauCeti.DualWeylModule.prodSchurMatrix_def` and `TauCeti.DualWeylModule.prodSchurMatrix_apply`:
  Kronecker-product definition and entry formula as the product over `τ` of the one-place Schur
  matrix entries.
* `TauCeti.DualWeylModule.prodSchurMatrix_map`: base change along any ring homomorphism `φ`.
* `TauCeti.DualWeylModule.map_prodSchurMatrix_mvPolynomialX`: `prodSchurMatrix μ z` is obtained by
  evaluating the universal integer-polynomial multi-place Schur matrix at `z`.
* `TauCeti.DualWeylModule.continuous_prodSchurMatrix`: continuity of `prodSchurMatrix μ` over any
  topological commutative ring.
* `TauCeti.DualWeylModule.conjTranspose_prodSchurMatrix`: conjugate transpose identity for
  `prodSchurMatrix μ z` over any commutative star ring.
* `TauCeti.DualWeylModule.prodSchurMatrix_one`, `TauCeti.DualWeylModule.prodSchurMatrix_mul`,
  `TauCeti.DualWeylModule.submatrix_prodSchurMatrix_mul_eq_det_pow_smul`,
  `TauCeti.DualWeylModule.prodSchurMatrix_eq_prod_det_pow_smul_submatrix`,
  `TauCeti.DualWeylModule.prodSchurMatrix_smul`: identity, rectangular multiplicativity,
  right-multiplication with full-column determinant factors, full columns split off on both
  sides, and factorwise homogeneity
  `∏ τ, t τ ^ (μ τ).card`.
* `TauCeti.DualWeylModule.prodSchurMatrix_diagonal`,
  `TauCeti.DualWeylModule.prodSchurMatrix_mulVec_evalVector_one_of_blockTriangular`,
  `TauCeti.DualWeylModule.trace_prodSchurMatrix`,
  `TauCeti.DualWeylModule.trace_prodSchurMatrix_diagonal_mul_prod_det`: diagonal action by
  products of tableau content monomials, upper-triangular highest-weight action, trace
  factorization, and the untwisted Weyl character alternant identity for arbitrary (possibly
  singular) diagonal families.
* `TauCeti.DualWeylModule.prodSchurMatrix_mulVec_coeff_bideterminant_of_col_eq_single`: a family of
  matrices that agree with the identity matrix on the columns in `S τ` fixes the product of the
  vectors of `δ τ`-coefficients of the standard bideterminants, for `δ τ` supported on rows in
  `S τ`.
* `TauCeti.DualWeylModule.coe_prodSchurRep_eq_kroneckerPi`,
  `TauCeti.DualWeylModule.coe_prodSchurRep_apply`, and
  `TauCeti.DualWeylModule.coe_prodSchurRep_mulSingle`: matrix formulas for `prodSchurRep`.
* `TauCeti.DualWeylModule.coe_prodSchurRep_eq_submatrix`: full columns of the shapes are powers of
  the determinants.
* `TauCeti.DualWeylModule.prodSchurRep_scalar`: families of scalar matrices act by scalars.
* `TauCeti.DualWeylModule.prodSchurRep_map`: base change of `prodSchurRep`.
* `TauCeti.DualWeylModule.trace_prodSchurRep_eq_prodSchurChar`: the trace of `prodSchurRep μ e g`
  equals `prodSchurChar N μ e g`.

## References

* C. De Concini, D. Eisenbud, and C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129–165.
* K. Akin, D. A. Buchsbaum, and J. Weyman, *Schur functors and Schur complexes*, Adv. Math.
  **44** (1982), 207–278.

Adapted from `src/Lib/GLn/SchurModule/SchurMatrix.lean` (`New.schur_apply_eq_prod`,
`New.schur_map`, `New.continuous_schur`, `New.schur_one`, `New.schur_mul_left`,
`New.schur_mul_right`, `New.schur_smul`, `New.schur_diagonal`, `New.weylRep`,
`New.weyl_character`) in `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
`prodSchurMatrix_mulVec_coeff_bideterminant_of_col_eq_single` is the multi-place form of
`New.schur_mulVec_coeff_nablaBasis` in `src/New/OneLift/ComparisonOperator/ExchangeData.lean` of the
same repository, at revision `72fead1`.
`prodSchurRep_scalar` is adapted from `New.Variety.weylRep_of_scalar` in
`src/Lib/Shimura/Transfer/WeightOccurs.lean` of its descendant
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix MvPolynomial

namespace TauCeti

namespace DualWeylModule

section CommRing

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ]
variable {N N' N'' : Φ → ℕ}

/-- The multi-place Schur matrix of a family of rectangular matrices
`z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R`, defined as the Kronecker product of the
one-place Schur matrices `schurMatrix (μ τ) (z τ)`. -/
noncomputable def prodSchurMatrix (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    Matrix (∀ τ : Φ, BoundedSSYT (N' τ) (μ τ)) (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R :=
  kroneckerPi fun τ ↦ schurMatrix (μ τ) (z τ)

/-- `prodSchurMatrix μ z` is the Kronecker product of the one-place Schur matrices
`schurMatrix (μ τ) (z τ)`. -/
theorem prodSchurMatrix_def (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodSchurMatrix μ z = kroneckerPi fun τ ↦ schurMatrix (μ τ) (z τ) :=
  (rfl)

/-- Each entry of `prodSchurMatrix μ z` is the product over `τ` of the corresponding entries of the
one-place Schur matrices `schurMatrix (μ τ) (z τ)`. -/
@[simp]
theorem prodSchurMatrix_apply (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R)
    (T : ∀ τ : Φ, BoundedSSYT (N' τ) (μ τ)) (U : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    prodSchurMatrix μ z T U = ∏ τ : Φ, schurMatrix (μ τ) (z τ) (T τ) (U τ) :=
  kroneckerPi_apply _ T U

/-- Base change of `prodSchurMatrix` along any ring homomorphism `φ : R →+* S`. -/
theorem prodSchurMatrix_map {S : Type*} [CommRing S] (μ : Φ → YoungDiagram) (φ : R →+* S)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    (prodSchurMatrix μ z).map φ = prodSchurMatrix μ (fun τ ↦ (z τ).map φ) := by
  rw [prodSchurMatrix, map_kroneckerPi]
  simp only [prodSchurMatrix, schurMatrix_map]

/-- **Integer polynomiality of multi-place Schur matrices.** The entries of `prodSchurMatrix μ z`
are obtained by evaluating the universal integer-polynomial multi-place Schur matrix at the entries
of `z`. -/
theorem map_prodSchurMatrix_mvPolynomialX (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    (prodSchurMatrix μ fun τ ↦
        Matrix.of fun b a ↦ (X (⟨τ, b, a⟩ : Σ τ : Φ, Fin (N' τ) × Fin (N τ)) :
          MvPolynomial (Σ τ : Φ, Fin (N' τ) × Fin (N τ)) ℤ)).map
        (aeval fun ⟨τ, b, a⟩ ↦ z τ b a) =
      prodSchurMatrix μ z := by
  have h := prodSchurMatrix_map μ
    (aeval (R := ℤ) fun ⟨τ, b, a⟩ ↦ z τ b a).toRingHom
    (fun τ ↦ Matrix.of fun b a ↦ (X (⟨τ, b, a⟩ : Σ τ : Φ, Fin (N' τ) × Fin (N τ)) :
      MvPolynomial (Σ τ : Φ, Fin (N' τ) × Fin (N τ)) ℤ))
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [h]
  congr 1
  ext τ b a
  simp

/-- **Continuity of multi-place Schur matrices.** Over any topological commutative ring,
`prodSchurMatrix μ` depends continuously on the family of matrices `z`. -/
theorem continuous_prodSchurMatrix [TopologicalSpace R] [IsTopologicalSemiring R]
    (μ : Φ → YoungDiagram) :
    Continuous (prodSchurMatrix (R := R) (N := N) (N' := N') μ) := by
  refine continuous_pi fun T ↦ continuous_pi fun U ↦ ?_
  simp only [prodSchurMatrix_apply]
  have h : ∀ τ : Φ, Continuous (fun z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R ↦
      schurMatrix (μ τ) (z τ) (T τ) (U τ)) := fun τ ↦
    ((continuous_apply (U τ)).comp ((continuous_apply (T τ)).comp
      (continuous_schurMatrix (R := R) (N := N τ) (N' := N' τ) (μ τ)))).comp (continuous_apply τ)
  fun_prop

/-- The conjugate transpose of a multi-place Schur matrix is the transpose of the multi-place Schur
matrix of the entrywise conjugate family, over any commutative star ring `R`. -/
theorem conjTranspose_prodSchurMatrix [StarRing R] (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    (prodSchurMatrix μ z)ᴴ = (prodSchurMatrix μ (fun τ ↦ (z τ).map star))ᵀ := by
  simp only [prodSchurMatrix_def, conjTranspose_kroneckerPi, transpose_kroneckerPi,
    conjTranspose_schurMatrix]

/-- The multi-place Schur matrix of the identity family is the identity matrix. -/
@[simp]
theorem prodSchurMatrix_one (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] :
    prodSchurMatrix μ (fun τ ↦ (1 : Matrix (Fin (N τ)) (Fin (N τ)) R)) = 1 := by
  classical
  simp only [prodSchurMatrix, schurMatrix_one, kroneckerPi_one]

/-- Rectangular multiplicativity of `prodSchurMatrix`:
`prodSchurMatrix μ (fun τ ↦ g τ * z τ) = prodSchurMatrix μ g * prodSchurMatrix μ z`. -/
@[simp]
theorem prodSchurMatrix_mul [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N'' τ)) (Fin (N' τ)) R)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodSchurMatrix μ (fun τ ↦ g τ * z τ) = prodSchurMatrix μ g * prodSchurMatrix μ z := by
  simp only [prodSchurMatrix, schurMatrix_mul, kroneckerPi_mul]

/-- Right-multiplication of `prodSchurMatrix` with full columns split off: if for each `τ` the
shape `ν τ` is `μ τ` with `d τ` full columns of height `N τ` prepended, then reindexing the source
tableaux by `BoundedSSYT.fullColumnsEquiv` splits off the determinant factor
`∏ τ, (g τ).det ^ d τ`. -/
theorem submatrix_prodSchurMatrix_mul_eq_det_pow_smul [DecidableEq Φ] {d : Φ → ℕ}
    {μ ν : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R)
    (g : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (N τ)) R) :
    (prodSchurMatrix ν (fun τ ↦ z τ * g τ)).submatrix id
        (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm =
      (∏ τ : Φ, (g τ).det ^ d τ) •
        ((prodSchurMatrix ν z).submatrix id
            (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm *
          prodSchurMatrix μ g) := by
  have hsub (w : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
      (prodSchurMatrix ν w).submatrix id
          (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm =
        kroneckerPi fun τ ↦ (schurMatrix (ν τ) (w τ)).submatrix id
          (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm := by
    ext T U
    simp [prodSchurMatrix, kroneckerPi_apply]
  rw [hsub, hsub, prodSchurMatrix, ← kroneckerPi_mul, ← kroneckerPi_smul]
  congr 1
  ext τ T U
  exact congrFun (congrFun (submatrix_schurMatrix_mul_eq_det_pow_smul (hμ τ) (hν τ) (h τ)
    (z τ) (g τ)) T) U

/-- **Full columns of a multi-place Schur matrix.** If each `ν τ` is `μ τ` with `d τ` columns of the
full height `N τ` prepended, both with at most `N τ` rows, then the Schur matrix of a family `g` of
square matrices for `ν` is `∏ τ, det (g τ) ^ d τ` times that for `μ`, the tableaux being matched by
deleting the full columns. -/
theorem prodSchurMatrix_eq_prod_det_pow_smul_submatrix {d : Φ → ℕ} {μ ν : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ, ∀ i < N τ, (ν τ).rowLen i = (μ τ).rowLen i + d τ)
    (g : ∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) R) :
    prodSchurMatrix ν g = (∏ τ, (g τ).det ^ d τ) • (prodSchurMatrix μ g).submatrix
      (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ))
      (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)) := by
  ext T U
  simp only [prodSchurMatrix_apply, Matrix.smul_apply, submatrix_apply, smul_eq_mul,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [schurMatrix_eq_det_pow_smul_submatrix (hμ τ) (hν τ) (h τ)]
  simp

/-- Factorwise homogeneity of `prodSchurMatrix`: scaling the `τ`-th matrix by `t τ` scales
`prodSchurMatrix` by `∏ τ, t τ ^ (μ τ).card`. -/
@[simp]
theorem prodSchurMatrix_smul (μ : Φ → YoungDiagram) (t : Φ → R)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodSchurMatrix μ (fun τ ↦ t τ • z τ) =
      (∏ τ : Φ, t τ ^ (μ τ).card) • prodSchurMatrix μ z := by
  simp only [prodSchurMatrix, schurMatrix_smul, kroneckerPi_smul]

/-- Diagonal families act diagonally through `prodSchurMatrix`, by the product over `τ` of the
weight monomials of the factor tableaux. -/
theorem prodSchurMatrix_diagonal (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (x : ∀ τ : Φ, Fin (N τ) → R) :
    prodSchurMatrix μ (fun τ ↦ diagonal (x τ)) =
      diagonal fun T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ) ↦
        ∏ τ : Φ, ∏ a : Fin (N τ), x τ a ^ BoundedSSYT.weight (T τ) a := by
  simp only [prodSchurMatrix, schurMatrix_diagonal, kroneckerPi_diagonal]

/-- Upper-triangular families act on the multi-place identity evaluation vector by the weight
`∏ τ, ∏ a, B τ a a ^ (μ τ).rowLen a`. -/
theorem prodSchurMatrix_mulVec_evalVector_one_of_blockTriangular [DecidableEq Φ]
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    {B : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (N τ)) R} (hB : ∀ τ, (B τ).BlockTriangular id) :
    prodSchurMatrix μ B *ᵥ
        (fun T : ∀ τ, BoundedSSYT (N τ) (μ τ) ↦
          ∏ τ, evalVector (μ τ) (hμ τ) (1 : Matrix (Fin (N τ)) (Fin (N τ)) R) (T τ)) =
      (∏ τ, ∏ a : Fin (N τ), B τ a a ^ (μ τ).rowLen a) •
        fun T : ∀ τ, BoundedSSYT (N τ) (μ τ) ↦
          ∏ τ, evalVector (μ τ) (hμ τ) (1 : Matrix (Fin (N τ)) (Fin (N τ)) R) (T τ) := by
  rw [prodSchurMatrix, kroneckerPi_mulVec_prod]
  ext T
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  simpa only [Pi.smul_apply, smul_eq_mul] using
    congrFun (schurMatrix_mulVec_evalVector_one_of_blockTriangular (μ τ) (hμ τ) (hB τ)) (T τ)

/-- Multi-place version of `schurMatrix_mulVec_coeff_bideterminant_of_col_eq_single`: over any
commutative ring `R`, if each `g τ` agrees with the identity matrix on columns in `S τ` and `δ τ`
is supported on rows in `S τ`, then `prodSchurMatrix μ g` fixes the product of the
monomial-coefficient vectors. -/
theorem prodSchurMatrix_mulVec_coeff_bideterminant_of_col_eq_single [DecidableEq Φ]
    {n : Φ → ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) {S : ∀ τ, Set (Fin (N τ))}
    {δ : ∀ τ, Fin (N τ) × Fin (n τ) →₀ ℕ} (hδ : ∀ τ, ∀ p ∈ (δ τ).support, p.1 ∈ S τ)
    {g : ∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) R}
    (hg : ∀ τ, ∀ a ∈ S τ, ∀ b : Fin (N τ), g τ b a = if b = a then 1 else 0) :
    prodSchurMatrix μ g *ᵥ
        (fun T ↦ ∏ τ, (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))).coeff (δ τ)) =
      fun T ↦ ∏ τ, (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ))).coeff (δ τ) := by
  rw [prodSchurMatrix_def,
    kroneckerPi_mulVec_prod _ fun τ U ↦ (bideterminant R (μ τ) (hμ τ) (ssytFilling U)).coeff (δ τ)]
  ext T
  exact Finset.prod_congr rfl fun τ _ ↦ congrFun
    (schurMatrix_mulVec_coeff_bideterminant_of_col_eq_single (μ τ) (hμ τ) (hδ τ) (hg τ)) (T τ)

/-- The trace of `prodSchurMatrix μ z` is the product over `τ` of the factor traces
`trace (schurMatrix (μ τ) (z τ))`. -/
theorem trace_prodSchurMatrix [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (N τ)) R) :
    trace (prodSchurMatrix μ z) = ∏ τ : Φ, trace (schurMatrix (μ τ) (z τ)) := by
  rw [prodSchurMatrix, trace_kroneckerPi]

/-- **Untwisted Weyl character formula for `prodSchurMatrix` on arbitrary diagonal families.**
If each `μ τ` has at most `N τ` rows, then for any `x : ∀ τ, Fin (N τ) → R` (including singular
diagonal matrices), the trace of `prodSchurMatrix μ (fun τ ↦ diagonal (x τ))` times the product of
the Vandermonde alternants equals the product of the shifted alternants. -/
theorem trace_prodSchurMatrix_diagonal_mul_prod_det [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (x : ∀ τ : Φ, Fin (N τ) → R) :
    trace (prodSchurMatrix μ (fun τ ↦ diagonal (x τ))) *
        ∏ τ : Φ, det (of fun a b : Fin (N τ) ↦ x τ a ^ (N τ - 1 - (b : ℕ))) =
      ∏ τ : Φ, det (of fun a b : Fin (N τ) ↦
        x τ a ^ ((μ τ).rowLen b + (N τ - 1 - b))) := by
  rw [trace_prodSchurMatrix, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun τ _ ↦ trace_schurMatrix_diagonal_mul_det (μ τ) (hμ τ) (x τ)

/-- The multi-place determinant-twisted Schur representation
`g ↦ (∏ τ, det (g τ) ^ e τ) • prodSchurMatrix μ g` as a group homomorphism from
`∏ τ, GL (Fin (N τ)) R` to `GL (∀ τ, BoundedSSYT (N τ) (μ τ)) R`. -/
noncomputable def prodSchurRep [DecidableEq Φ] (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] :
    (∀ τ : Φ, GL (Fin (N τ)) R) →* GL (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R :=
  MonoidHom.toHomUnits
    { toFun := fun g ↦ kroneckerPi fun τ ↦
        (schurRep (μ τ) (e τ) (g τ) : Matrix (BoundedSSYT (N τ) (μ τ))
          (BoundedSSYT (N τ) (μ τ)) R)
      map_one' := by simp [kroneckerPi_one]
      map_mul' := fun g h ↦ by
        simp only [Pi.mul_apply, map_mul, Units.val_mul, kroneckerPi_mul] }

/-- Underlying matrix of `prodSchurRep μ e g` as a Kronecker product of one-place `schurRep`
matrices. -/
theorem coe_prodSchurRep_eq_kroneckerPi [DecidableEq Φ] (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (g : ∀ τ : Φ, GL (Fin (N τ)) R) :
    (prodSchurRep μ e g : Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ))
      (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R) =
      kroneckerPi fun τ ↦
        (schurRep (μ τ) (e τ) (g τ) : Matrix (BoundedSSYT (N τ) (μ τ))
          (BoundedSSYT (N τ) (μ τ)) R) := by
  simp only [prodSchurRep, MonoidHom.coe_toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk]

/-- `prodSchurRep μ e g` equals `(∏ τ, det (g τ) ^ e τ) • prodSchurMatrix μ g`. -/
@[simp]
theorem coe_prodSchurRep_apply [DecidableEq Φ] (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (g : ∀ τ : Φ, GL (Fin (N τ)) R) :
    (prodSchurRep μ e g : Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ))
      (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R) =
      (∏ τ : Φ, ((GeneralLinearGroup.det (g τ) ^ e τ : Rˣ) : R)) •
        prodSchurMatrix μ (fun τ ↦ (g τ : Matrix (Fin (N τ)) (Fin (N τ)) R)) := by
  simp only [coe_prodSchurRep_eq_kroneckerPi, coe_schurRep_apply, kroneckerPi_smul, prodSchurMatrix]

/-- **Scalar matrices act by scalars.** On the family of scalar matrices `t τ`, `prodSchurRep μ e`
is the scalar `∏ τ, t τ ^ (N τ * e τ + |μ τ|)`. -/
theorem prodSchurRep_scalar [DecidableEq Φ] (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (t : Φ → Rˣ) :
    prodSchurRep μ e (fun τ ↦ GeneralLinearGroup.scalar (Fin (N τ)) (t τ)) =
      GeneralLinearGroup.scalar _ (∏ τ, t τ ^ (N τ * e τ + (μ τ).card)) := by
  have hscalar (τ : Φ) : (GeneralLinearGroup.scalar (Fin (N τ)) (t τ) :
      Matrix (Fin (N τ)) (Fin (N τ)) R) = (t τ : R) • 1 := by
    rw [GeneralLinearGroup.coe_scalar, scalar_apply, smul_one_eq_diagonal]
  apply Units.ext
  simp only [coe_prodSchurRep_apply, hscalar, prodSchurMatrix_smul, prodSchurMatrix_one,
    GeneralLinearGroup.det_scalar, Fintype.card_fin, GeneralLinearGroup.coe_scalar, scalar_apply,
    ← smul_one_eq_diagonal, smul_smul, ← Finset.prod_mul_distrib, Units.coe_prod]
  congr 1
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [_root_.zpow_add, _root_.zpow_mul, zpow_natCast, zpow_natCast, Units.val_mul,
    Units.val_pow_eq_pow_val]

/-- **Full columns are powers of the determinant.** If each `ν τ` is `μ τ` with `d τ` columns of the
full height `N τ` prepended, both with at most `N τ` rows, then `prodSchurRep ν e` is
`prodSchurRep μ (e + d)`, the tableaux being matched by deleting the full columns. -/
theorem coe_prodSchurRep_eq_submatrix [DecidableEq Φ] {d : Φ → ℕ} {μ ν : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ, ∀ i < N τ, (ν τ).rowLen i = (μ τ).rowLen i + d τ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (ν τ))] (e : Φ → ℤ) (g : ∀ τ, GL (Fin (N τ)) R) :
    (prodSchurRep ν e g).val = (prodSchurRep μ (fun τ ↦ e τ + d τ) g).val.submatrix
      (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ))
      (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)) := by
  rw [coe_prodSchurRep_apply, coe_prodSchurRep_apply,
    prodSchurMatrix_eq_prod_det_pow_smul_submatrix hμ hν h, smul_smul, submatrix_smul,
    ← Finset.prod_mul_distrib]
  simp only [_root_.zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val,
    GeneralLinearGroup.val_det_apply, Pi.smul_apply]

/-- `prodSchurRep` commutes with base change along any ring homomorphism `φ : R →+* S`. -/
theorem prodSchurRep_map {S : Type*} [CommRing S] [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (e : Φ → ℤ) [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (φ : R →+* S)
    (g : ∀ τ : Φ, GL (Fin (N τ)) R) :
    prodSchurRep μ e (fun τ ↦ GeneralLinearGroup.map φ (g τ)) =
      GeneralLinearGroup.map φ (prodSchurRep μ e g) := by
  apply Units.ext
  simp only [coe_prodSchurRep_eq_kroneckerPi, schurRep_map, GeneralLinearGroup.val_map_apply,
    map_kroneckerPi]

/-- Evaluating `prodSchurRep` on a single-coordinate group element `Pi.mulSingle τ₀ k` gives a
Kronecker product equal to `1` at every place `τ ≠ τ₀` and `schurRep (μ τ₀) (e τ₀) k` at `τ₀`. -/
theorem coe_prodSchurRep_mulSingle [DecidableEq Φ] (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (τ₀ : Φ) (k : GL (Fin (N τ₀)) R) :
    (prodSchurRep μ e (Pi.mulSingle (M := fun τ ↦ GL (Fin (N τ)) R) τ₀ k) :
        Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R) =
      kroneckerPi (Function.update
        (β := fun τ ↦ Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) R)
        (fun _ ↦ 1) τ₀ (schurRep (μ τ₀) (e τ₀) k : Matrix _ _ R)) := by
  rw [coe_prodSchurRep_eq_kroneckerPi]
  congr 1
  funext τ
  rw [Pi.apply_mulSingle (fun τ (g : GL (Fin (N τ)) R) ↦ Units.val (schurRep (μ τ) (e τ) g))
    (fun _ ↦ by rw [map_one, Units.val_one])]
  by_cases hτ : τ = τ₀
  · subst hτ
    rw [Pi.mulSingle_eq_same, Function.update_self]
  · rw [Pi.mulSingle_eq_of_ne hτ, Function.update_of_ne hτ]

/-- The trace of the product-group representation `prodSchurRep μ e g` equals
`prodSchurChar N μ e g`. -/
theorem trace_prodSchurRep_eq_prodSchurChar [DecidableEq Φ] (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (g : ∀ τ : Φ, GL (Fin (N τ)) R) :
    trace (prodSchurRep μ e g : Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ))
      (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R) = prodSchurChar N μ e g := by
  rw [coe_prodSchurRep_eq_kroneckerPi, trace_kroneckerPi, prodSchurChar_def]

/-- `prodSchurRep` of equal families of Young diagrams, read through the identification of their
tableaux. -/
theorem coe_prodSchurRep_congr [DecidableEq Φ] {ν₁ ν₂ : Φ → YoungDiagram} (h : ∀ τ, ν₁ τ = ν₂ τ)
    [i₁ : ∀ τ, DecidableEq (BoundedSSYT (N τ) (ν₁ τ))]
    [i₂ : ∀ τ, DecidableEq (BoundedSSYT (N τ) (ν₂ τ))]
    (e : Φ → ℤ) (g : ∀ τ, GL (Fin (N τ)) R) :
    (prodSchurRep (R := R) ν₁ e g).val = (prodSchurRep ν₂ e g).val.submatrix
      (Equiv.piCongrRight fun τ ↦ Equiv.cast (congrArg (BoundedSSYT (N τ)) (h τ)))
      (Equiv.piCongrRight fun τ ↦ Equiv.cast (congrArg (BoundedSSYT (N τ)) (h τ))) := by
  obtain rfl : ν₁ = ν₂ := funext h
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  ext x y
  simp [Equiv.piCongrRight]

/-- The matrices of the multi-place Schur representation depend continuously on the point. -/
theorem continuous_coe_prodSchurRep [DecidableEq Φ] (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [TopologicalSpace R] [IsTopologicalRing R]
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] :
    Continuous fun g : ∀ τ, GL (Fin (N τ)) R ↦ (prodSchurRep μ e g).val := by
  simp only [coe_prodSchurRep_apply]
  have h (τ : Φ) : Continuous fun g : ∀ τ, GL (Fin (N τ)) R ↦ g τ := continuous_apply τ
  refine Continuous.smul (continuous_finsetProd _ fun τ _ ↦ Units.continuous_val.comp
    ((GeneralLinearGroup.continuous_det.comp (h τ)).zpow (e τ)))
    ((continuous_prodSchurMatrix μ).comp
      (continuous_pi fun τ ↦ Units.continuous_val.comp (h τ)))

/-- **The multi-place Schur representation is continuous.** -/
theorem continuous_prodSchurRep [DecidableEq Φ] (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [TopologicalSpace R] [IsTopologicalRing R]
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] :
    Continuous (prodSchurRep (R := R) (N := N) μ e) :=
  (MonoidHom.continuous_iff_continuous_val _).2 (continuous_coe_prodSchurRep μ e)

end CommRing

section Combine

variable {Φ : Type*} (P : Φ → Prop) [DecidablePred P]

/-- The coordinates of the combined diagrams, equal to `ν` at the indices with `P` and to `μ` at the
others, are pairs of coordinates of `ν` and of `μ`. -/
def combineCoordEquiv (N : Φ → ℕ) (ν : {τ // P τ} → YoungDiagram) (μ : Φ → YoungDiagram) :
    (∀ τ, BoundedSSYT (N τ) (Function.extend Subtype.val ν μ τ)) ≃
      (∀ τ : {τ // P τ}, BoundedSSYT (N τ) (ν τ)) × (∀ τ : {τ // ¬P τ}, BoundedSSYT (N τ) (μ τ)) :=
  (Equiv.piEquivPiSubtypeProd P _).trans <| Equiv.prodCongr
    (Equiv.piCongrRight fun τ ↦ Equiv.cast (congrArg _ (Subtype.val_injective.extend_apply ν μ τ)))
    (Equiv.piCongrRight fun τ ↦ Equiv.cast (congrArg _ (Function.extend_val_apply' τ.property)))

variable {P}

/-- The coordinate equivalence first splits the indices and then casts the tableaux. -/
theorem coe_combineCoordEquiv (N : Φ → ℕ) (ν : {τ // P τ} → YoungDiagram) (μ : Φ → YoungDiagram) :
    ⇑(combineCoordEquiv P N ν μ) = Prod.map
      (Equiv.piCongrRight fun τ ↦
        Equiv.cast (congrArg _ (Subtype.val_injective.extend_apply ν μ τ)))
      (Equiv.piCongrRight fun τ ↦ Equiv.cast (congrArg _ (Function.extend_val_apply' τ.property)))
        ∘ Equiv.piEquivPiSubtypeProd P _ := by
  rw [combineCoordEquiv]
  rfl

/-- The first factor reads the coordinate at an index satisfying `P`. -/
@[simp]
theorem combineCoordEquiv_apply_pos {N : Φ → ℕ}
    {ν : {τ // P τ} → YoungDiagram} {μ : Φ → YoungDiagram}
    (x : ∀ τ, BoundedSSYT (N τ) (Function.extend Subtype.val ν μ τ)) (τ : {τ // P τ}) :
    (combineCoordEquiv P N ν μ x).1 τ =
      Equiv.cast (congrArg (BoundedSSYT (N τ))
        (Subtype.val_injective.extend_apply ν μ τ)) (x τ) := by
  rw [coe_combineCoordEquiv]
  rfl

/-- The second factor reads the coordinate at an index outside `P`. -/
@[simp]
theorem combineCoordEquiv_apply_neg {N : Φ → ℕ}
    {ν : {τ // P τ} → YoungDiagram} {μ : Φ → YoungDiagram}
    (x : ∀ τ, BoundedSSYT (N τ) (Function.extend Subtype.val ν μ τ)) (τ : {τ // ¬P τ}) :
    (combineCoordEquiv P N ν μ x).2 τ =
      Equiv.cast (congrArg (BoundedSSYT (N τ)) (Function.extend_val_apply' τ.property)) (x τ) := by
  rw [coe_combineCoordEquiv]
  rfl

/-- The inverse reads the first factor at an index satisfying `P`. -/
@[simp]
theorem combineCoordEquiv_symm_apply_pos {N : Φ → ℕ}
    {ν : {τ // P τ} → YoungDiagram} {μ : Φ → YoungDiagram}
    (y : (∀ τ : {τ // P τ}, BoundedSSYT (N τ) (ν τ)) ×
      (∀ τ : {τ // ¬P τ}, BoundedSSYT (N τ) (μ τ)))
    (τ : {τ // P τ}) : (combineCoordEquiv P N ν μ).symm y τ =
      (Equiv.cast (congrArg (BoundedSSYT (N τ))
        (Subtype.val_injective.extend_apply ν μ τ))).symm (y.1 τ) := by
  apply (Equiv.cast (congrArg (BoundedSSYT (N τ))
    (Subtype.val_injective.extend_apply ν μ τ))).injective
  rw [Equiv.apply_symm_apply, ← combineCoordEquiv_apply_pos, Equiv.apply_symm_apply]

/-- The inverse reads the second factor at an index outside `P`. -/
@[simp]
theorem combineCoordEquiv_symm_apply_neg {N : Φ → ℕ}
    {ν : {τ // P τ} → YoungDiagram} {μ : Φ → YoungDiagram}
    (y : (∀ τ : {τ // P τ}, BoundedSSYT (N τ) (ν τ)) ×
      (∀ τ : {τ // ¬P τ}, BoundedSSYT (N τ) (μ τ)))
    (τ : {τ // ¬P τ}) : (combineCoordEquiv P N ν μ).symm y τ =
      (Equiv.cast (congrArg (BoundedSSYT (N τ))
        (Function.extend_val_apply' τ.property))).symm (y.2 τ) := by
  apply (Equiv.cast (congrArg (BoundedSSYT (N τ))
    (Function.extend_val_apply' τ.property))).injective
  rw [Equiv.apply_symm_apply, ← combineCoordEquiv_apply_neg, Equiv.apply_symm_apply]

end Combine

end DualWeylModule

end TauCeti
