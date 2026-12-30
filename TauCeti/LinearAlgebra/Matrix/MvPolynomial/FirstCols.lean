/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.FamilySubst
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MulLeft

/-!
# Splitting off the first columns of a family of variable matrices

Let `R` be a commutative semiring, `Φ` an index type of places, `N` a row index type, `p : ℕ`, and
`L` a column index type. A polynomial `F ∈ MvPolynomial (Φ × N × (Fin p ⊕ L)) R` in the entries of
a family of variable matrices can be viewed as a polynomial in the first `p` columns with
coefficients in `MvPolynomial (Φ × N × L) R` via `TauCeti.inFirstCols`.

Under `TauCeti.inFirstCols`, the simultaneous two-sided matrix substitution
`TauCeti.familyMvPolynomialSubst A (fun τ ↦ Matrix.fromBlocks 1 0 0 (B τ))` (which fixes the
first `p` columns on the right and acts by `B τ` on the remaining columns `L`) factors as the
coefficient map `familyMvPolynomialSubst A B` followed by left row multiplication
`Matrix.prodMvPolynomialMulLeft (fun τ ↦ (A τ).map C)` on the first `p` columns.

## Main definitions

* `TauCeti.inFirstCols`: views a polynomial in `Φ × N × (Fin p ⊕ L)` as a polynomial in the first
  `p` columns with coefficients in `MvPolynomial (Φ × N × L) R`.

## Main results

* `TauCeti.inFirstCols_def`, `TauCeti.inFirstCols_X_inl`, `TauCeti.inFirstCols_X_inr`: the defining
  formula of `inFirstCols` and its values on variables.
* `TauCeti.inFirstCols_comp_familyMvPolynomialSubst_fromBlocks`: factorization of
  `familyMvPolynomialSubst A (fromBlocks 1 0 0 B)` through `inFirstCols`.

## Attribution

Adapted and generalized from `New.Rows.inFirstCols` and
`New.Rows.fockPairing_inFirstCols_twoSidedSubst` in
`src/New/OneLift/ComparisonOperator/DeterminantProducts.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), where the results were stated over `ℂ`.
-/

public section

noncomputable section

open Matrix MvPolynomial

namespace TauCeti

/-- Views a polynomial in `Φ × N × (Fin p ⊕ L)` over a commutative semiring `R` as a polynomial in
the first `p` columns `(τ, i, a)` with coefficients in `MvPolynomial (Φ × N × L) R`. -/
def inFirstCols {R Φ N L : Type*} [CommSemiring R] {p : ℕ} :
    MvPolynomial (Φ × N × (Fin p ⊕ L)) R →ₐ[R]
      MvPolynomial ((_ : Φ) × N × Fin p) (MvPolynomial (Φ × N × L) R) :=
  aeval fun ⟨τ, i, j⟩ ↦
    Sum.elim (fun a : Fin p ↦ X ⟨τ, i, a⟩) (fun l : L ↦ C (X (τ, i, l))) j

/-- The defining formula of `inFirstCols`. -/
theorem inFirstCols_def {R Φ N L : Type*} [CommSemiring R] {p : ℕ} :
    (inFirstCols : MvPolynomial (Φ × N × (Fin p ⊕ L)) R →ₐ[R] _) =
      aeval fun x ↦ Sum.elim (fun a : Fin p ↦ X ⟨x.1, x.2.1, a⟩)
        (fun l : L ↦ C (X (x.1, x.2.1, l))) x.2.2 := by
  rfl

/-- `inFirstCols` sends a variable in the first `p` columns to the corresponding outer variable. -/
@[simp]
theorem inFirstCols_X_inl {R Φ N L : Type*} [CommSemiring R] {p : ℕ}
    (τ : Φ) (i : N) (a : Fin p) :
    inFirstCols (R := R) (L := L) (X (τ, i, Sum.inl a)) = X ⟨τ, i, a⟩ :=
  aeval_X _ _

/-- `inFirstCols` sends a variable in the remaining columns `L` to a constant polynomial in the
first `p` columns. -/
@[simp]
theorem inFirstCols_X_inr {R Φ N L : Type*} [CommSemiring R] {p : ℕ}
    (τ : Φ) (i : N) (l : L) :
    inFirstCols (R := R) (p := p) (X (τ, i, Sum.inr l)) = C (X (τ, i, l)) :=
  aeval_X _ _

/-- Under `inFirstCols`, the simultaneous two-sided substitution
`familyMvPolynomialSubst A (fun τ ↦ fromBlocks 1 0 0 (B τ))` factors as
`familyMvPolynomialSubst A B` on coefficients followed by left row multiplication
`prodMvPolynomialMulLeft (fun τ ↦ (A τ).map C)` on the first `p` columns. -/
theorem inFirstCols_comp_familyMvPolynomialSubst_fromBlocks
    {R Φ N L : Type*} [CommSemiring R] [Fintype N] [Fintype L]
    {p : ℕ} (A : Φ → Matrix N N R) (B : Φ → Matrix L L R) :
    (inFirstCols (R := R) (Φ := Φ) (N := N) (L := L) (p := p)).comp
        (familyMvPolynomialSubst A fun τ ↦ Matrix.fromBlocks 1 0 0 (B τ)) =
      ((Matrix.prodMvPolynomialMulLeft fun τ ↦ (A τ).map C).restrictScalars R).comp
        ((MvPolynomial.mapAlgHom (familyMvPolynomialSubst A B)).comp inFirstCols) := by
  classical
  refine algHom_ext fun ⟨τ, i, j⟩ ↦ ?_
  cases j with
  | inl a =>
    simp [familyMvPolynomialSubst_X, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_sum_type, mvPolynomialX_apply]
  | inr l =>
    simp [familyMvPolynomialSubst_X, Matrix.mul_apply, Fintype.sum_sum_type,
      mvPolynomialX_apply]

end TauCeti
