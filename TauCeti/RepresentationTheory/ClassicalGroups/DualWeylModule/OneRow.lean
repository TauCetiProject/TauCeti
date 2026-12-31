/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete

/-!
# Schur matrices for one-row diagrams and symmetric powers

For any Young diagram `μ` with at most one row (`hμ : μ.colLen 0 ≤ 1`), the bounded semistandard
tableaux of shape `μ` in `N` letters are uniquely determined by their weight `T.weight : Fin N →₀ ℕ`
(via `TauCeti.BoundedSSYT.rowMultisetEquiv` and `TauCeti.BoundedSSYT.weight_eq_toFinsupp`). This
file identifies the standard bideterminants and Schur matrices of one-row diagrams with monomials
and symmetric powers over every commutative ring and for arbitrary rectangular matrices.

## Main results

* `TauCeti.DualWeylModule.bideterminant_of_colLen_le_one`: for `μ.colLen 0 ≤ 1`, the standard
  bideterminant of `T` is the monomial `∏ s, X (s, 0) ^ T.weight s` in the first-column variables.
* `TauCeti.DualWeylModule.schurMatrix_of_colLen_le_one`: for every commutative ring `R`,
  rectangular matrix `z : Matrix (Fin N') (Fin N) R`, and one-row tableaux `T, U` of shape `μ`,
  `schurMatrix μ z T U` is the coefficient of `U.weight` in
  `∏ s, (∑ t, C (z s t) * X t) ^ T.weight s`.
* `TauCeti.DualWeylModule.schurMatrix_apply_eq_coeff_polynomialAction_of_colLen_le_one`: for a
  square matrix `g`, `schurMatrix μ g T U` is the coefficient of `U.weight` in the image of the
  monomial of exponent `T.weight` under `TauCeti.polynomialAction gᵀ`. The source monomial indexes
  the row, so `schurMatrix μ g` is the transpose of the matrix of `polynomialAction gᵀ` on
  monomials, whose columns are indexed by the source; it is not in general the matrix of
  `polynomialAction g`.
* `TauCeti.DualWeylModule.schurMatrix_bot`, `TauCeti.DualWeylModule.schurRep_bot_zero`: the Schur
  matrices of the empty diagram are the identity, and its untwisted Schur representation is trivial.

## Provenance

Adapted and generalized from `New.exists_equiv_schur_one_row_eq_symPowMatrix` in
`src/Lib/GLn/SchurModule/SchurMatrix.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where the
statement was proved for square matrices over `ℂ` with `N > 1`; here it holds over any
commutative ring `R`, for any rectangular matrix `z : Matrix (Fin N') (Fin N) R`, and for any
Young diagram `μ` with `μ.colLen 0 ≤ 1`.

The form in terms of the polynomial action follows `New.Columns.exists_schur_eq_symPowMatrix` in
`grh/src/New/UpperBound/Divisibility/HeckeEdges.lean` of `grh-lean` (revision
`72fead102f663d5c7a407964a13dc0cf9d977207`), where the symmetric power is a dedicated matrix
`New.symPowMatrix`; here it is expressed through `TauCeti.polynomialAction` and deduced from
`TauCeti.DualWeylModule.schurMatrix_of_colLen_le_one`.
-/

public section

open MvPolynomial Matrix Finset

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} [CommRing R]

/-- For a one-row Young diagram (`hμ : μ.colLen 0 ≤ 1`), the standard bideterminant of `T` is the
monomial `∏ s, X (s, 0) ^ T.weight s` in the first-column variables. -/
theorem bideterminant_of_colLen_le_one {N : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 1)
    (T : BoundedSSYT N μ) :
    bideterminant R μ hμ (ssytFilling T) =
      ∏ s : Fin N, (X (s, (0 : Fin 1)) : MvPolynomial (Fin N × Fin 1) R) ^ T.weight s := by
  classical
  rw [bideterminant_eq_prod_range R μ _ _ le_rfl,
    ← Fin.prod_univ_eq_prod_range (fun j ↦ columnMinor R μ hμ (ssytFilling T) j) (μ.rowLen 0)]
  have hcol (j : Fin (μ.rowLen 0)) :
      columnMinor R μ hμ (ssytFilling T) j.val =
        X (BoundedSSYT.rowEntry T j, (0 : Fin 1)) := by
    have hc : μ.colLen j.val = 1 :=
      le_antisymm (((μ.colLen_anti 0 j.val (Nat.zero_le _)).trans hμ))
        (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt))
    rw [columnMinor_def, Matrix.mvPolynomialMinor_eq_det_submatrix,
      ← Matrix.det_reindex_self (finCongr hc)]
    simp only [Matrix.det_fin_one, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm,
      finCongr_apply, Matrix.mvPolynomialX_apply]
    congr 1
    exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
  rw [Finset.prod_congr rfl fun j _ ↦ hcol j,
    ← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := BoundedSSYT.rowEntry T)
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).right]), Finset.prod_const,
    BoundedSSYT.weight_apply_eq_count hμ T s, BoundedSSYT.rowMultiset_def, Multiset.count_map]
  simp [Finset.card, Finset.filter_val, eq_comm]

/-- **One-row Schur matrix as a symmetric power.** Over every commutative ring `R`, for any
Young diagram `μ` with `μ.colLen 0 ≤ 1`, any rectangular matrix `z : Matrix (Fin N') (Fin N) R`,
and tableaux `T : BoundedSSYT N' μ`, `U : BoundedSSYT N μ`, `schurMatrix μ z T U` is the
coefficient of `U.weight` in `∏ s, (∑ t, C (z s t) * X t) ^ T.weight s`. -/
theorem schurMatrix_of_colLen_le_one {N' N : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 1)
    (z : Matrix (Fin N') (Fin N) R) (T : BoundedSSYT N' μ) (U : BoundedSSYT N μ) :
    schurMatrix μ z T U =
      (∏ s : Fin N', (∑ t : Fin N, C (z s t) * X t) ^ T.weight s).coeff U.weight := by
  classical
  have hexp := mvPolynomialMulLeft_bideterminant μ hμ z T
  simp_rw [bideterminant_of_colLen_le_one hμ] at hexp
  have hren_prod : mvPolynomialMulLeft z
      (∏ s : Fin N', (X (s, (0 : Fin 1)) : MvPolynomial (Fin N' × Fin 1) R) ^ T.weight s) =
      MvPolynomial.rename (fun t : Fin N ↦ (t, (0 : Fin 1)))
        (∏ s : Fin N', (∑ t : Fin N, C (z s t) * X t) ^ T.weight s) := by
    simp only [map_prod, map_pow, map_sum, map_mul, rename_C, rename_X, mvPolynomialMulLeft_X]
  have hren_rhs : ∑ V : BoundedSSYT N μ,
      schurMatrix μ z T V •
        ∏ t : Fin N, (X (t, (0 : Fin 1)) : MvPolynomial (Fin N × Fin 1) R) ^ V.weight t =
      MvPolynomial.rename (fun t : Fin N ↦ (t, (0 : Fin 1)))
        (∑ V : BoundedSSYT N μ, schurMatrix μ z T V • monomial V.weight (1 : R)) := by
    simp only [map_sum, smul_eq_C_mul, map_mul, rename_C, rename_monomial]
    refine Finset.sum_congr rfl fun V _ ↦ congrArg (C _ * ·) ?_
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_mapDomain_index_inj
      (fun _ _ h ↦ (Prod.mk.inj h).left), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [hren_prod, hren_rhs] at hexp
  have hinj : Function.Injective (fun t : Fin N ↦ (t, (0 : Fin 1))) :=
    fun _ _ h ↦ (Prod.mk.inj h).left
  have hpoly := MvPolynomial.rename_injective _ hinj hexp
  have hcoeff := congrArg (fun p : MvPolynomial (Fin N) R ↦ p.coeff U.weight) hpoly
  rw [coeff_sum, Finset.sum_eq_single U] at hcoeff
  · simpa [smul_eq_C_mul, coeff_C_mul] using hcoeff.symm
  · intro V _ hVU
    rw [smul_eq_C_mul, coeff_C_mul, coeff_monomial,
      ite_eq_right (fun (hw : U.weight = V.weight) ↦
        hVU (BoundedSSYT.weight_injective_of_colLen_le_one hμ hw.symm)), mul_zero]
  · intro hU
    exact absurd (Finset.mem_univ U) hU

/-- **One-row Schur matrix through the polynomial action.** For a Young diagram `μ` with at most
one row (`hμ : μ.colLen 0 ≤ 1`), a square matrix `g : Matrix (Fin k) (Fin k) R` and tableaux
`T U : BoundedSSYT k μ`, the Schur matrix entry `schurMatrix μ g T U` is the coefficient of
`X ^ U.weight` in the image `polynomialAction gᵀ (X ^ T.weight)` of the monomial `X ^ T.weight`
under the substitution of standard vectors by the transpose of `g`. -/
theorem schurMatrix_apply_eq_coeff_polynomialAction_of_colLen_le_one {k : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ 1) (g : Matrix (Fin k) (Fin k) R) (T U : BoundedSSYT k μ) :
    schurMatrix μ g T U = (polynomialAction gᵀ (monomial T.weight 1)).coeff U.weight := by
  rw [schurMatrix_of_colLen_le_one hμ g T U, polynomialAction_monomial, C_1, one_mul]
  simp only [transpose_apply]

/-- The Schur matrix of the empty diagram is the identity, for every square matrix. -/
@[simp]
theorem schurMatrix_bot {k : ℕ} [DecidableEq (BoundedSSYT k ⊥)] (g : Matrix (Fin k) (Fin k) R) :
    schurMatrix (⊥ : YoungDiagram) g = 1 := by
  have hcol : (⊥ : YoungDiagram).colLen 0 ≤ 1 := by simp
  have hw (T : BoundedSSYT k (⊥ : YoungDiagram)) : T.weight = 0 := by
    ext i
    have hsum := T.sum_weight
    rw [show (⊥ : YoungDiagram).card = 0 by simp [YoungDiagram.card],
      Finset.sum_eq_zero_iff] at hsum
    exact hsum i (Finset.mem_univ i)
  ext T U
  rw [Subsingleton.elim U T, schurMatrix_apply_eq_coeff_polynomialAction_of_colLen_le_one hcol, hw,
    monomial_zero', C_1, map_one, AddMonoidAlgebra.coeff_one_zero, Matrix.one_apply_eq]

/-- The untwisted Schur representation of the empty diagram is trivial. -/
@[simp]
theorem schurRep_bot_zero {k : ℕ} [DecidableEq (BoundedSSYT k ⊥)] (g : GL (Fin k) R) :
    schurRep (⊥ : YoungDiagram) 0 g = 1 :=
  Units.ext (by simp)

end DualWeylModule

end TauCeti
