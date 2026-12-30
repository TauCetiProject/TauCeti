/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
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
  `TauCeti.inFirstCols_X_inr`, `TauCeti.inFirstCols_symm_C_C`, `TauCeti.inFirstCols_symm_X`,
  `TauCeti.inFirstCols_symm_C_X`: the defining formula of `inFirstCols` and its forward and
  inverse values on constants and variables.
* `TauCeti.eval_map_aeval_inFirstCols`, `TauCeti.eval_map_inFirstCols`: evaluating `inFirstCols F`
  on coefficients and `P`-columns equals evaluating `F` at the block-column matrices
  `Matrix.fromCols (x τ) (z τ)`.
* `TauCeti.inFirstCols_comp_familyMvPolynomialSubst_fromBlocks`,
  `TauCeti.inFirstCols_familyMvPolynomialSubst_fromBlocks`: factorization of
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

/-- `inFirstCols.symm` sends a nested constant `C (C r)` to `C r`. -/
@[simp]
theorem inFirstCols_symm_C_C {R Φ N P L : Type*} [CommSemiring R] (r : R) :
    (inFirstCols (R := R) (Φ := Φ) (N := N) (P := P) (L := L)).symm (C (C r)) = C r := by
  rw [AlgEquiv.symm_apply_eq, inFirstCols_C]

/-- `inFirstCols.symm` sends an outer variable `X ⟨τ, i, a⟩` to the `P`-column variable
`X (τ, i, Sum.inl a)`. -/
@[simp]
theorem inFirstCols_symm_X {R Φ N P L : Type*} [CommSemiring R]
    (τ : Φ) (i : N) (a : P) :
    (inFirstCols (R := R) (L := L)).symm (X ⟨τ, i, a⟩) = X (τ, i, Sum.inl a) := by
  rw [AlgEquiv.symm_apply_eq, inFirstCols_X_inl]

/-- `inFirstCols.symm` sends a constant polynomial `C (X (τ, i, l))` to the `L`-column variable
`X (τ, i, Sum.inr l)`. -/
@[simp]
theorem inFirstCols_symm_C_X {R Φ N P L : Type*} [CommSemiring R]
    (τ : Φ) (i : N) (l : L) :
    (inFirstCols (R := R) (P := P)).symm (C (X (τ, i, l))) = X (τ, i, Sum.inr l) := by
  rw [AlgEquiv.symm_apply_eq, inFirstCols_X_inr]

/-- Evaluating the coefficients of `inFirstCols F` at `z` and then the `P`-columns at `x` over an
`R`-algebra `S` equals evaluating `F` at the block-column matrices `Matrix.fromCols (x τ) (z τ)`. -/
theorem eval_map_aeval_inFirstCols {R S Φ N P L : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (x : Φ → Matrix N P S) (z : Φ → Matrix N L S)
    (F : MvPolynomial (Φ × N × (P ⊕ L)) R) :
    eval (fun v ↦ x v.1 v.2.1 v.2.2)
        (map (↑(aeval (R := R) fun v : Φ × N × L ↦ z v.1 v.2.1 v.2.2)) (inFirstCols F)) =
      aeval (fun v ↦ Matrix.fromCols (x v.1) (z v.1) v.2.1 v.2.2) F := by
  rw [eval_map]
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F v hF =>
    rcases v with ⟨τ, i, a | l⟩ <;> simp [hF]

/-- Evaluating the coefficients of `inFirstCols F` at `z` and then the `P`-columns at `x` equals
evaluating `F` at the block-column matrices `Matrix.fromCols (x τ) (z τ)`. -/
theorem eval_map_inFirstCols {R Φ N P L : Type*} [CommSemiring R]
    (x : Φ → Matrix N P R) (z : Φ → Matrix N L R)
    (F : MvPolynomial (Φ × N × (P ⊕ L)) R) :
    eval (fun v ↦ x v.1 v.2.1 v.2.2)
        (map (eval fun v ↦ z v.1 v.2.1 v.2.2) (inFirstCols F)) =
      eval (fun v ↦ Matrix.fromCols (x v.1) (z v.1) v.2.1 v.2.2) F := by
  simpa using eval_map_aeval_inFirstCols x z F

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

/-- Applied form of `inFirstCols_comp_familyMvPolynomialSubst_fromBlocks`. -/
theorem inFirstCols_familyMvPolynomialSubst_fromBlocks
    {R Φ N P L : Type*} [CommSemiring R] [Fintype N] [Fintype P] [DecidableEq P] [Fintype L]
    (A : Φ → Matrix N N R) (B : Φ → Matrix L L R)
    (F : MvPolynomial (Φ × N × (P ⊕ L)) R) :
    inFirstCols (familyMvPolynomialSubst A (fun τ ↦ Matrix.fromBlocks 1 0 0 (B τ)) F) =
      Matrix.prodMvPolynomialMulLeft (fun τ ↦ (A τ).map C)
        (MvPolynomial.map (familyMvPolynomialSubst A B) (inFirstCols F)) := by
  simpa [AlgHom.comp_apply] using
    DFunLike.congr_fun (inFirstCols_comp_familyMvPolynomialSubst_fromBlocks (P := P) A B) F

end TauCeti
