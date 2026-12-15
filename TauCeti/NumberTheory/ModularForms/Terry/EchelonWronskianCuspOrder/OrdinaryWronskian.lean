/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Cheng Guu
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# Coefficients at the original row exponents of an echelon Wronskian

This file isolates the finite-dimensional determinant calculation behind the exact cusp order
of a Serre Wronskian.  If the `i`-th echelon germ has leading coefficient `c i` and shifted
order `alpha i`, then the coefficient at this original row exponent in its `j`-th normalized
derivative is `c i * (alpha i / width) ^ j`. This coefficient may vanish when differentiation
cancels the original leading term; it is the derivative's leading coefficient only when nonzero.
-/

public noncomputable section

open Finset Matrix
open Polynomial

namespace TauCeti.EchelonWronskian

/-- The matrix of coefficients at the original row exponents of the normalized iterated
derivatives. Entries may vanish; a nonzero entry is the corresponding leading coefficient. -/
def leadingMatrix (n : ℕ) (width : ℂ) (alpha c : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ c i * (alpha i / width) ^ (j : ℕ)

/-- There are `n.choose 2` strictly ordered pairs in `Fin n`.  This form is convenient for
extracting a constant factor from the Vandermonde product. -/
lemma prod_Ioi_const (n : ℕ) (z : ℂ) :
    (∏ i : Fin n, ∏ _j ∈ Ioi i, z) = z ^ n.choose 2 := by
  classical
  let pairs :=
    {p ∈ (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)) | p.1 < p.2}
  calc
    (∏ i : Fin n, ∏ _j ∈ Ioi i, z) =
        ∏ i : Fin n, ∏ j : Fin n, if i < j then z else 1 := by
      apply Finset.prod_congr rfl
      intro i _hi
      rw [← Finset.prod_filter]
      congr 1
      ext j
      simp
    _ = ∏ p ∈ (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)),
        if p.1 < p.2 then z else 1 :=
      (Finset.prod_product' _ _ _).symm
    _ = ∏ _p ∈ pairs, z := by
      rw [Finset.prod_filter]
    _ = z ^ pairs.card := by simp
    _ = z ^ n.choose 2 := by
      have hpairs : pairs.card = n.choose 2 := by
        simpa [pairs] using
          (Finset.card_product_filter_lt (s := (univ : Finset (Fin n))))
      rw [hpairs]

/-- The monic polynomial computing the coefficient at the original row exponent after `j`
changing-weight Serre derivatives starting at weight `weight`. Its evaluation may vanish;
the resulting coefficient is a leading coefficient only when nonzero. -/
@[expose]
public def serreLeadingPolynomial (weight : ℂ) (j : ℕ) : ℂ[X] :=
  ∏ m ∈ range j, (X - C ((weight + 2 * (m : ℂ)) / 12))

lemma serreLeadingPolynomial_monic (weight : ℂ) (j : ℕ) :
    (serreLeadingPolynomial weight j).Monic := by
  apply Polynomial.monic_prod_of_monic
  intro m _hm
  exact Polynomial.monic_X_sub_C _

lemma natDegree_serreLeadingPolynomial (weight : ℂ) (j : ℕ) :
    (serreLeadingPolynomial weight j).natDegree = j := by
  rw [serreLeadingPolynomial, Polynomial.natDegree_prod_of_monic]
  · simp
  · intro m _hm
    exact Polynomial.monic_X_sub_C _

/-- The matrix of coefficients at the original row exponents for changing-weight Serre
derivatives. A coefficient is a derivative leading coefficient only when nonzero. -/
@[expose]
public def serreLeadingMatrix (n : ℕ) (width weight : ℂ) (alpha c : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ c i * (serreLeadingPolynomial weight j).eval (alpha i / width)

@[simp]
theorem serreLeadingMatrix_apply (n : ℕ) (width weight : ℂ) (alpha c : Fin n → ℂ)
    (i j : Fin n) :
    serreLeadingMatrix n width weight alpha c i j =
      c i * (serreLeadingPolynomial weight j).eval (alpha i / width) :=
  rfl

/-- Lower-degree Serre corrections do not change the Vandermonde determinant. -/
theorem det_serreLeadingMatrix (n : ℕ) (width weight : ℂ) (alpha c : Fin n → ℂ) :
    (serreLeadingMatrix n width weight alpha c).det =
      (∏ i, c i) * ∏ i, ∏ j ∈ Ioi i, (alpha j / width - alpha i / width) := by
  rw [show serreLeadingMatrix n width weight alpha c = Matrix.of (fun (i j : Fin n) ↦
      c i * (Matrix.of (fun (i j : Fin n) ↦
        (serreLeadingPolynomial weight (j : ℕ)).eval (alpha i / width))) i j) by rfl,
    Matrix.det_mul_column,
    ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun i ↦ alpha i / width) (fun j : Fin n ↦ serreLeadingPolynomial weight (j : ℕ))
      (fun j ↦ natDegree_serreLeadingPolynomial weight (j : ℕ))
      (fun j ↦ serreLeadingPolynomial_monic weight (j : ℕ)),
    Matrix.det_vandermonde]

/-- Exact width-normalized leading coefficient for changing-weight Serre derivatives. -/
theorem det_serreLeadingMatrix_exact (n : ℕ) (width weight : ℂ)
    (alpha c : Fin n → ℂ) :
    (serreLeadingMatrix n width weight alpha c).det =
      width⁻¹ ^ n.choose 2 * (∏ i, c i) *
        ∏ i, ∏ j ∈ Ioi i, (alpha j - alpha i) := by
  rw [det_serreLeadingMatrix]
  simp_rw [div_sub_div_same, div_eq_mul_inv]
  simp_rw [Finset.prod_mul_distrib]
  rw [prod_Ioi_const]
  ac_rfl

/-- The changing-weight Serre leading coefficient is nonzero for distinct shifted orders and
nonzero row-leading coefficients. -/
theorem det_serreLeadingMatrix_ne_zero (n : ℕ) {width weight : ℂ}
    {alpha c : Fin n → ℂ} (hwidth : width ≠ 0) (halpha : Function.Injective alpha)
    (hc : ∀ i, c i ≠ 0) : (serreLeadingMatrix n width weight alpha c).det ≠ 0 := by
  rw [det_serreLeadingMatrix]
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦ hc i) ?_
  rw [← Matrix.det_vandermonde]
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j hij
  apply halpha
  exact mul_right_cancel₀ hwidth ((div_eq_div_iff hwidth hwidth).mp hij)

/-- The determinant of the leading matrix is the row-leading-coefficient product times the
Vandermonde product in the normalized shifted orders. -/
theorem det_leadingMatrix (n : ℕ) (width : ℂ) (alpha c : Fin n → ℂ) :
    (leadingMatrix n width alpha c).det =
      (∏ i, c i) * ∏ i, ∏ j ∈ Ioi i, (alpha j / width - alpha i / width) := by
  rw [show leadingMatrix n width alpha c =
      Matrix.of (fun i j ↦ c i * Matrix.vandermonde (fun i ↦ alpha i / width) i j) by
        ext i j
        rfl,
    Matrix.det_mul_column, Matrix.det_vandermonde]

/-- Exact width-normalized form of the leading coefficient.  The exponent `n.choose 2` is
`n * (n - 1) / 2`. -/
theorem det_leadingMatrix_exact (n : ℕ) (width : ℂ) (alpha c : Fin n → ℂ) :
    (leadingMatrix n width alpha c).det =
      width⁻¹ ^ n.choose 2 * (∏ i, c i) *
        ∏ i, ∏ j ∈ Ioi i, (alpha j - alpha i) := by
  rw [det_leadingMatrix]
  simp_rw [div_sub_div_same, div_eq_mul_inv]
  simp_rw [Finset.prod_mul_distrib]
  rw [prod_Ioi_const]
  ac_rfl

/-- Distinct shifted orders and nonzero leading coefficients give a nonzero Wronskian leading
coefficient.  In particular, no separate Wronskian-nonvanishing hypothesis is needed. -/
theorem det_leadingMatrix_ne_zero (n : ℕ) {width : ℂ} {alpha c : Fin n → ℂ}
    (hwidth : width ≠ 0) (halpha : Function.Injective alpha) (hc : ∀ i, c i ≠ 0) :
    (leadingMatrix n width alpha c).det ≠ 0 := by
  rw [det_leadingMatrix]
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦ hc i) ?_
  rw [← Matrix.det_vandermonde]
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j hij
  apply halpha
  exact mul_right_cancel₀ hwidth ((div_eq_div_iff hwidth hwidth).mp hij)

end TauCeti.EchelonWronskian

end
