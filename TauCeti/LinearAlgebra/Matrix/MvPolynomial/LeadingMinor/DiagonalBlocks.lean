/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.LeadingMinor.Basic

/-!
# Leading principal minors of the two diagonal blocks

Let `a` and `b` be finite linearly ordered index types. A polynomial function on `a × a` matrices
and one on `b × b` matrices pull back to polynomial functions on `(a ⊕ b) × (a ⊕ b)` matrices
through the two diagonal blocks `X ↦ X_{aa}` and `X ↦ X_{bb}`. On variables this is
`MvPolynomial.rename` along `Prod.map Sum.inl Sum.inl` and `Prod.map Sum.inr Sum.inr`.

This file studies the product of the pulled back products of leading principal minors of the two
blocks, with exponents `e` and `f`,

`TauCeti.diagonalBlocksLeadingMinorProd R e f = ∏ᵢ Δᵢ(X_{aa}) ^ eᵢ * ∏ⱼ Δⱼ(X_{bb}) ^ fⱼ`.

For partitions `r` and `s` with exponents `e = TauCeti.leadingMinorExponent r` and
`f = TauCeti.leadingMinorExponent s`, this is the polynomial
`p_{r,s} = ∏ᵢ Δᵢ ^ (rᵢ - rᵢ₊₁) ∏ⱼ Δ'ⱼ ^ (sⱼ - sⱼ₊₁)` of Eischen, Harris, Li and Skinner. Read as a
polynomial on the holomorphic tangent space of `U(n, n)`, with `n = a ⊕ b`, it is the symbol of
their algebraic differential operators (`TauCeti.leadingMinorRaisingOperator`). It is homogeneous
of degree `∑ᵢ rᵢ + ∑ⱼ sⱼ`, has integer coefficients and takes the value `1` at the identity matrix.

## Main definitions

* `TauCeti.diagonalBlocksLeadingMinorProd R e f`: the product of leading principal minors of the
  upper left `a × a` block with exponents `e` and of the lower right `b × b` block with exponents
  `f`.

## Main results

* `TauCeti.diagonalBlocksLeadingMinorProd_zero` and `TauCeti.diagonalBlocksLeadingMinorProd_add`:
  the product is multiplicative in the exponents.
* `TauCeti.isHomogeneous_diagonalBlocksLeadingMinorProd` and
  `TauCeti.isHomogeneous_diagonalBlocksLeadingMinorProd_leadingMinorExponent`: it is homogeneous
  of degree the sum of the parts of the two weights, that is, of the two partitions.
* `TauCeti.map_diagonalBlocksLeadingMinorProd`: it has integer coefficients.
* `TauCeti.eval_diagonalBlocksLeadingMinorProd_one`: its value at the identity matrix is `1`; in
  particular it is nonzero over a nontrivial ring
  (`TauCeti.diagonalBlocksLeadingMinorProd_ne_zero`).
* `TauCeti.diagonalBlocksLeadingMinorProd_leadingMinorExponent_one_zero`: for the partition of the
  first block with all parts `1` and the zero partition of the second, it is the determinant of
  the upper left block.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  Forum Math. Pi 8 (2020), §4.4.5, (98)–(99).
-/

public section

open MvPolynomial Matrix Finset

namespace TauCeti

variable {R : Type*} [CommRing R] {a b : Type*} [Fintype a] [LinearOrder a] [Fintype b]
  [LinearOrder b]

variable (R) in
/-- The product of leading principal minors of the two diagonal blocks of the generic
`(a ⊕ b) × (a ⊕ b)` matrix: those of the upper left `a × a` block with exponents `e`, times those
of the lower right `b × b` block with exponents `f`. -/
noncomputable def diagonalBlocksLeadingMinorProd (e : a → ℕ) (f : b → ℕ) :
    MvPolynomial ((a ⊕ b) × (a ⊕ b)) R :=
  rename (Prod.map Sum.inl Sum.inl) (leadingMinorProd R e) *
    rename (Prod.map Sum.inr Sum.inr) (leadingMinorProd R f)

/-- The defining formula of `TauCeti.diagonalBlocksLeadingMinorProd`. -/
theorem diagonalBlocksLeadingMinorProd_def (e : a → ℕ) (f : b → ℕ) :
    diagonalBlocksLeadingMinorProd R e f =
      rename (Prod.map Sum.inl Sum.inl) (leadingMinorProd R e) *
        rename (Prod.map Sum.inr Sum.inr) (leadingMinorProd R f) := (rfl)

/-- With all exponents zero, the product of leading principal minors of the two blocks is `1`. -/
@[simp]
theorem diagonalBlocksLeadingMinorProd_zero :
    diagonalBlocksLeadingMinorProd R (0 : a → ℕ) (0 : b → ℕ) = 1 := by
  simp [diagonalBlocksLeadingMinorProd]

/-- Adding exponents multiplies the products of leading principal minors of the two blocks. -/
theorem diagonalBlocksLeadingMinorProd_add (e e' : a → ℕ) (f f' : b → ℕ) :
    diagonalBlocksLeadingMinorProd R (e + e') (f + f') =
      diagonalBlocksLeadingMinorProd R e f * diagonalBlocksLeadingMinorProd R e' f' := by
  simp only [diagonalBlocksLeadingMinorProd, leadingMinorProd_add, map_mul]
  ring

/-- The product of leading principal minors of the two blocks is homogeneous of degree the sum of
the parts of the weights `leadingMinorWeight e` and `leadingMinorWeight f`. -/
theorem isHomogeneous_diagonalBlocksLeadingMinorProd (e : a → ℕ) (f : b → ℕ) :
    (diagonalBlocksLeadingMinorProd R e f).IsHomogeneous
      (∑ i, leadingMinorWeight e i + ∑ j, leadingMinorWeight f j) :=
  (isHomogeneous_leadingMinorProd e).rename_isHomogeneous.mul
    (isHomogeneous_leadingMinorProd f).rename_isHomogeneous

/-- For partitions `r` and `s`, the product of leading principal minors of the two blocks with
exponents `leadingMinorExponent r` and `leadingMinorExponent s` is homogeneous of degree the sum of
all the parts of `r` and `s`. -/
theorem isHomogeneous_diagonalBlocksLeadingMinorProd_leadingMinorExponent {r : a → ℕ}
    {s : b → ℕ} (hr : Antitone r) (hs : Antitone s) :
    (diagonalBlocksLeadingMinorProd R (leadingMinorExponent r)
      (leadingMinorExponent s)).IsHomogeneous (∑ i, r i + ∑ j, s j) := by
  simpa only [leadingMinorWeight_leadingMinorExponent hr,
    leadingMinorWeight_leadingMinorExponent hs] using
    isHomogeneous_diagonalBlocksLeadingMinorProd (R := R) (leadingMinorExponent r)
      (leadingMinorExponent s)

/-- The product of leading principal minors of the two blocks has integer coefficients: mapping
coefficients along a ring homomorphism sends it to the product with the same exponents over the
target. -/
@[simp]
theorem map_diagonalBlocksLeadingMinorProd {S : Type*} [CommRing S] (φ : R →+* S) (e : a → ℕ)
    (f : b → ℕ) :
    MvPolynomial.map φ (diagonalBlocksLeadingMinorProd R e f) =
      diagonalBlocksLeadingMinorProd S e f := by
  simp [diagonalBlocksLeadingMinorProd, map_rename]

/-- Restricting the entries of the identity matrix along an injective map of indices gives the
entries of the identity matrix. -/
theorem one_apply_comp_prodMap {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {e : ι → κ}
    (he : Function.Injective e) :
    (fun ij : κ × κ ↦ (1 : Matrix κ κ R) ij.1 ij.2) ∘ Prod.map e e =
      fun ij : ι × ι ↦ (1 : Matrix ι ι R) ij.1 ij.2 := by
  funext ij
  exact congrFun (congrFun (submatrix_one e he) ij.1) ij.2

/-- The product of leading principal minors of the two blocks takes the value `1` at the identity
matrix, whose diagonal blocks are identity matrices. -/
@[simp]
theorem eval_diagonalBlocksLeadingMinorProd_one (e : a → ℕ) (f : b → ℕ) :
    eval (fun ij : (a ⊕ b) × (a ⊕ b) ↦ (1 : Matrix (a ⊕ b) (a ⊕ b) R) ij.1 ij.2)
      (diagonalBlocksLeadingMinorProd R e f) = 1 := by
  rw [diagonalBlocksLeadingMinorProd, map_mul, eval_rename, eval_rename,
    one_apply_comp_prodMap Sum.inl_injective, one_apply_comp_prodMap Sum.inr_injective,
    eval_leadingMinorProd_one, eval_leadingMinorProd_one, one_mul]

/-- Over a nontrivial ring the product of leading principal minors of the two blocks is nonzero. -/
theorem diagonalBlocksLeadingMinorProd_ne_zero [Nontrivial R] (e : a → ℕ) (f : b → ℕ) :
    diagonalBlocksLeadingMinorProd R e f ≠ 0 :=
  fun h ↦ by simpa [h] using eval_diagonalBlocksLeadingMinorProd_one (R := R) e f

/-- For the partition of the first block with all parts `1` and the zero partition of the second,
the product of leading principal minors of the two blocks is the determinant of the upper left
block. -/
theorem diagonalBlocksLeadingMinorProd_leadingMinorExponent_one_zero :
    diagonalBlocksLeadingMinorProd R (leadingMinorExponent (1 : a → ℕ))
        (leadingMinorExponent (0 : b → ℕ)) =
      rename (Prod.map Sum.inl Sum.inl) (mvPolynomialX a a R).det := by
  rw [diagonalBlocksLeadingMinorProd, leadingMinorProd_leadingMinorExponent_one,
    leadingMinorExponent_zero, leadingMinorProd_zero, map_one, mul_one]

end TauCeti
