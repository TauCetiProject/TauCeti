/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.FamilySubst
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MulLeft

/-!
# Splitting off the first columns of a family of variable matrices

Let `R` be a commutative semiring, `Φ` an index type of places, `N` a row index type, and `P, L`
column index types. A polynomial `F ∈ MvPolynomial (Φ × N × (P ⊕ L)) R` in the entries of a family
of variable matrices can be viewed as a polynomial in the `P`-columns with coefficients in
`MvPolynomial (Φ × N × L) R` via the `R`-algebra equivalence `TauCeti.inFirstCols`, built from
Mathlib's `MvPolynomial.renameEquiv` and `MvPolynomial.sumAlgEquiv`.

Under `TauCeti.inFirstCols`, the simultaneous two-sided matrix substitution
`TauCeti.familyMvPolynomialSubst A (fun τ ↦ Matrix.fromBlocks 1 0 0 (B τ))` (which fixes the
`P`-columns on the right and acts by `B τ` on the remaining columns `L`) factors as the
coefficient map `familyMvPolynomialSubst A B` followed by left row multiplication
`Matrix.prodMvPolynomialMulLeft (fun τ ↦ (A τ).map C)` on the `P`-columns.

## Main definitions

* `TauCeti.inFirstCols`: the `R`-algebra equivalence viewing a polynomial in `Φ × N × (P ⊕ L)` as
  a polynomial in the `P`-columns with coefficients in `MvPolynomial (Φ × N × L) R`.

## Main results

* `TauCeti.inFirstCols_def`, `TauCeti.inFirstCols_C`, `TauCeti.inFirstCols_X_inl`,
  `TauCeti.inFirstCols_X_inr`: the defining formula of `inFirstCols` and its values on constants
  and variables.
* `TauCeti.inFirstCols_comp_familyMvPolynomialSubst_fromBlocks`: factorization of
  `familyMvPolynomialSubst A (fromBlocks 1 0 0 B)` through `inFirstCols`.

## Attribution

Adapted and generalized from `New.Rows.inFirstCols` and
`New.Rows.fockPairing_inFirstCols_twoSidedSubst` in
`src/New/OneLift/ComparisonOperator/DeterminantProducts.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), where the results were stated over `ℂ` with
`P = Fin p`.
-/

public section

noncomputable section

open Matrix MvPolynomial

namespace TauCeti

/-- Views a polynomial in `Φ × N × (P ⊕ L)` over a commutative semiring `R` as a polynomial in
the `P`-columns `(τ, i, a)` with coefficients in `MvPolynomial (Φ × N × L) R`. -/
def inFirstCols {R Φ N P L : Type*} [CommSemiring R] :
    MvPolynomial (Φ × N × (P ⊕ L)) R ≃ₐ[R]
      MvPolynomial ((_ : Φ) × N × P) (MvPolynomial (Φ × N × L) R) :=
  (renameEquiv R
    (((Equiv.refl Φ).prodCongr (Equiv.prodSumDistrib N P L)).trans
      ((Equiv.prodSumDistrib Φ (N × P) (N × L)).trans
        ((Equiv.sigmaEquivProd Φ (N × P)).symm.sumCongr (Equiv.refl _))))).trans
    (sumAlgEquiv R ((_ : Φ) × N × P) (Φ × N × L))

/-- The defining formula of `inFirstCols`. -/
theorem inFirstCols_def {R Φ N P L : Type*} [CommSemiring R] :
    (inFirstCols : MvPolynomial (Φ × N × (P ⊕ L)) R ≃ₐ[R]
      MvPolynomial ((_ : Φ) × N × P) (MvPolynomial (Φ × N × L) R)) =
      (renameEquiv R
        (((Equiv.refl Φ).prodCongr (Equiv.prodSumDistrib N P L)).trans
          ((Equiv.prodSumDistrib Φ (N × P) (N × L)).trans
            ((Equiv.sigmaEquivProd Φ (N × P)).symm.sumCongr (Equiv.refl _))))).trans
        (sumAlgEquiv R ((_ : Φ) × N × P) (Φ × N × L)) := by
  rfl

/-- `inFirstCols` sends a constant polynomial `C r` to `C (C r)`. -/
@[simp]
theorem inFirstCols_C {R Φ N P L : Type*} [CommSemiring R] (r : R) :
    inFirstCols (R := R) (Φ := Φ) (N := N) (P := P) (L := L) (C r) = C (C r) := by
  simp [inFirstCols_def, sumAlgEquiv_C_inl]

/-- `inFirstCols` sends a variable in the `P`-columns to the corresponding outer variable. -/
@[simp]
theorem inFirstCols_X_inl {R Φ N P L : Type*} [CommSemiring R]
    (τ : Φ) (i : N) (a : P) :
    inFirstCols (R := R) (L := L) (X (τ, i, Sum.inl a)) = X ⟨τ, i, a⟩ := by
  simp [inFirstCols_def, sumAlgEquiv_X_inl]

/-- `inFirstCols` sends a variable in the remaining columns `L` to a constant polynomial in the
`P`-columns. -/
@[simp]
theorem inFirstCols_X_inr {R Φ N P L : Type*} [CommSemiring R]
    (τ : Φ) (i : N) (l : L) :
    inFirstCols (R := R) (P := P) (X (τ, i, Sum.inr l)) = C (X (τ, i, l)) := by
  simp [inFirstCols_def, sumAlgEquiv_X_inr]

/-- Under `inFirstCols`, the simultaneous two-sided substitution
`familyMvPolynomialSubst A (fun τ ↦ fromBlocks 1 0 0 (B τ))` factors as
`familyMvPolynomialSubst A B` on coefficients followed by left row multiplication
`prodMvPolynomialMulLeft (fun τ ↦ (A τ).map C)` on the `P`-columns. -/
theorem inFirstCols_comp_familyMvPolynomialSubst_fromBlocks
    {R Φ N P L : Type*} [CommSemiring R] [Fintype N] [Fintype P] [DecidableEq P] [Fintype L]
    (A : Φ → Matrix N N R) (B : Φ → Matrix L L R) :
    (inFirstCols (R := R) (Φ := Φ) (N := N) (P := P) (L := L)).toAlgHom.comp
        (familyMvPolynomialSubst A fun τ ↦ Matrix.fromBlocks 1 0 0 (B τ)) =
      ((Matrix.prodMvPolynomialMulLeft fun τ ↦ (A τ).map C).restrictScalars R).comp
        ((MvPolynomial.mapAlgHom (familyMvPolynomialSubst A B)).comp inFirstCols.toAlgHom) := by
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
