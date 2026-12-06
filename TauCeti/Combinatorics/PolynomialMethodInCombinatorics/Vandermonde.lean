/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Algebra.MvPolynomial.Coeff

/-!
# Coefficients of a power times the Vandermonde product

`MvPolynomial.coeff_sum_pow_mul_vandermonde` expands the Vandermonde determinant and applies
the multinomial coefficient formula. The scaled terms form the determinant of evaluations of
the monic polynomials `descPochhammer`.
-/

public section

open Finset

namespace MvPolynomial

/-- Alon's coefficient formula (Lemma 4.4 in *Combinatorial Nullstellensatz*):
if the exponents sum to `m + r.choose 2`, scaling the coefficient of `X ^ c` in the
`m`th power of the sum of variables times the Vandermonde product by `∏ i, (c i).factorial`
gives `m.factorial` times the Vandermonde product in the exponents. -/
theorem coeff_sum_pow_mul_vandermonde {r m : ℕ} (c : Fin r → ℕ)
    (hc : ∑ i, c i = m + r.choose 2) :
    ((∑ i, X i) ^ m * ∏ i, ∏ j ∈ Ioi i, (X j - X i) : MvPolynomial (Fin r) ℤ).coeff
        (Finsupp.equivFunOnFinite.symm c) * ∏ i, ((c i).factorial : ℤ) =
      (m.factorial : ℤ) * ∏ i, ∏ j ∈ Ioi i, ((c j : ℤ) - c i) := by
  classical
  have hsum (π : Equiv.Perm (Fin r)) : ∑ i, (π i : ℕ) = r.choose 2 := by
    rw [Equiv.sum_comp π Fin.val, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i),
      Finset.sum_range_id,
      Nat.choose_two_right]
  have hv : (∏ i : Fin r, ∏ j ∈ Ioi i, (X j - X i) : MvPolynomial (Fin r) ℤ) =
      ∑ π : Equiv.Perm (Fin r), Equiv.Perm.sign π • ∏ i, X i ^ (π i : ℕ) := by
    rw [← Matrix.det_vandermonde, ← Matrix.det_transpose, Matrix.det_apply]
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply]
  have hd : (∏ i : Fin r, ∏ j ∈ Ioi i, ((c j : ℤ) - c i)) =
      ∑ π : Equiv.Perm (Fin r), Equiv.Perm.sign π •
        ∏ i, ((c i).descFactorial (π i : ℕ) : ℤ) := by
    rw [← Matrix.det_vandermonde,
      Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
        (fun i ↦ (c i : ℤ)) (fun j ↦ descPochhammer ℤ j)
        (fun j ↦ descPochhammer_natDegree ℤ j) (fun j ↦ monic_descPochhammer ℤ j),
      ← Matrix.det_transpose, Matrix.det_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply, descPochhammer_eval_eq_descFactorial]
  simp only [hv, hd, Finset.mul_sum, coeff_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hdeg : ∑ i, c i = m + ∑ i, (π i : ℕ) := (hsum π) ▸ hc
  have hπ := coeff_sum_X_pow_mul_prod_X_pow_mul_factorials_of_sum (R := ℤ)
    (Finsupp.equivFunOnFinite.symm c) (Finsupp.equivFunOnFinite.symm fun i ↦ (π i : ℕ))
    (m := m) (by simpa only [Finsupp.coe_equivFunOnFinite_symm] using hdeg)
  simp only [Finsupp.coe_equivFunOnFinite_symm] at hπ
  rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul_apply, smul_mul_assoc, mul_smul_comm, hπ]

end MvPolynomial
