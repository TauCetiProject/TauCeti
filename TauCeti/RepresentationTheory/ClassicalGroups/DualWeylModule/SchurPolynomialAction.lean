/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.OneRow
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# One-row Schur matrices as the symmetric power of the polynomial action

For a one-row Young diagram the Schur matrix is the matrix of a symmetric power. This file records
that symmetric power concretely, as the matrix of the substitution of standard vectors
`TauCeti.polynomialAction` on the degree-`n` monomials: for a square matrix `g`, a one-row diagram
`μ` and tableaux `T`, `U`, the entry `TauCeti.DualWeylModule.schurMatrix μ g T U` is the coefficient
of the monomial `X ^ U.weight` in `polynomialAction gᵀ (X ^ T.weight)`
(`TauCeti.DualWeylModule.schurMatrix_apply_eq_coeff_polynomialAction`).

This identifies the weight representation on a one-row diagram with the symmetric power carried by
the polynomial action. It is the bridge used to recognise the weight space at an infinite place,
where the source weight has a single row, inside the Frobenius-cycle representation
`TauCeti.FrobeniusCycle.letterRep`, which acts on monomials through the same substitution.

## Provenance

The symmetric-power reading of a one-row Schur matrix follows `New.Columns.exists_schur_eq_symPowMatrix`
in `grh/src/New/UpperBound/Divisibility/HeckeEdges.lean` of grh-lean
(https://github.com/lsernau/grh-lean, revision `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), where the symmetric power is a dedicated matrix
`New.symPowMatrix`; here it is the matrix of `TauCeti.polynomialAction` on monomials, and the
one-row identity it rests on (`TauCeti.DualWeylModule.schurMatrix_of_colLen_le_one`) is already on
`main`.
-/

public section

open Matrix MvPolynomial

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} [CommRing R]

/-- **One-row Schur matrix as the symmetric power of the polynomial action.** For a Young diagram
`μ` with at most one row (`hμ : μ.colLen 0 ≤ 1`), a square matrix `g : Matrix (Fin k) (Fin k) R`
and tableaux `T U : BoundedSSYT k μ`, the Schur matrix entry `schurMatrix μ g T U` is the
coefficient of `X ^ U.weight` in the image `polynomialAction gᵀ (X ^ T.weight)` of the monomial
`X ^ T.weight` under the substitution of standard vectors by the transpose of `g`. -/
theorem schurMatrix_apply_eq_coeff_polynomialAction {k : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ 1) (g : Matrix (Fin k) (Fin k) R) (T U : BoundedSSYT k μ) :
    schurMatrix μ g T U = (polynomialAction gᵀ (monomial T.weight 1)).coeff U.weight := by
  rw [schurMatrix_of_colLen_le_one hμ g T U, polynomialAction_monomial_one]
  simp only [transpose_apply]

end DualWeylModule

end TauCeti
