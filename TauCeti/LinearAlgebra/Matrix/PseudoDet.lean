/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Matrix.PosDef

/-!
# Generalized determinants

`Matrix.pseudoDet` is the signed trailing coefficient of a matrix's characteristic polynomial.
For a Hermitian matrix over `RCLike` it is the product of the nonzero eigenvalues, so it remains
positive for singular positive semidefinite matrices, as required for improper Gaussian densities.
It agrees with the determinant on nonsingular matrices and is `1` for the zero matrix.
For rectangular `A` and `B` the generalized determinants of `A B` and `B A` agree, although the two
products have different sizes.
-/

public section

noncomputable section

open Finset Polynomial
open scoped ComplexOrder

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The **generalized determinant** `|Q|*`, the product of the nonzero eigenvalues for a
Hermitian matrix over `RCLike`: up to sign, the lowest nonzero coefficient of the characteristic
polynomial. It is `1` for the zero matrix. -/
def pseudoDet (Q : Matrix ι ι R) : R :=
  (-1) ^ (Fintype.card ι - Q.charpoly.natTrailingDegree) * Q.charpoly.trailingCoeff

/-- Unfolding `pseudoDet`. -/
theorem pseudoDet_def (Q : Matrix ι ι R) :
    pseudoDet Q =
      (-1) ^ (Fintype.card ι - Q.charpoly.natTrailingDegree) * Q.charpoly.trailingCoeff :=
  (rfl)

/-- The generalized determinant of the zero matrix is `1`. -/
@[simp]
theorem pseudoDet_zero : pseudoDet (0 : Matrix ι ι R) = 1 := by
  nontriviality R
  simp [pseudoDet_def, charpoly_zero, natTrailingDegree_X_pow, trailingCoeff_X_pow]

/-- For Hermitian `Q`, the generalized determinant is the product of the nonzero eigenvalues. -/
theorem IsHermitian.pseudoDet_eq_prod_eigenvalues {𝕜 : Type*} [RCLike 𝕜]
    {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian) :
    pseudoDet Q = ∏ i with hQ.eigenvalues i ≠ 0, (hQ.eigenvalues i : 𝕜) := by
  set e := hQ.eigenvalues
  set s := univ.filter fun i ↦ ¬e i = 0
  set p : 𝕜[X] := ∏ i ∈ s, (X - C (e i : 𝕜))
  -- The charpoly is `X ^ m p`, with `m` the number of zero eigenvalues and `p 0 ≠ 0`.
  have hp0 : p.coeff 0 = (-1) ^ #s * ∏ i ∈ s, (e i : 𝕜) := by
    simp [p, coeff_zero_eq_eval_zero, eval_prod, prod_neg]
  have hne : p.coeff 0 ≠ 0 := by
    rw [hp0]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (prod_ne_zero_iff.2 fun i hi ↦ RCLike.ofReal_ne_zero.2 (mem_filter.1 hi).2)
  have hpc : p.trailingCoeff = p.coeff 0 := trailingCoeff_eq_coeff_zero hne
  have hp : p.natTrailingDegree = 0 := natTrailingDegree_eq_zero.2 (Or.inr hne)
  have hprod : Q.charpoly = ∏ i, (X - C (e i : 𝕜)) := hQ.charpoly_eq
  have hchar : Q.charpoly = X ^ #(univ.filter fun i ↦ e i = 0) * p := by
    rw [hprod,
      ← prod_filter_mul_prod_filter_not univ fun i ↦ e i = 0]
    congr 1
    rw [prod_congr rfl fun i hi ↦ by
      rw [(mem_filter.1 hi).2, RCLike.ofReal_zero, C_0, sub_zero], prod_const]
  have htc : (X ^ #(univ.filter fun i ↦ e i = 0) : 𝕜[X]).trailingCoeff *
      p.trailingCoeff ≠ 0 := by
    simpa [hpc] using hne
  have hcard : Fintype.card ι - #(univ.filter fun i ↦ e i = 0) = #s := by
    rw [← card_univ, ← card_filter_add_card_filter_not fun i ↦ e i = 0]
    exact Nat.add_sub_cancel_left _ _
  rw [pseudoDet_def, hchar, natTrailingDegree_mul' htc]
  simp only [natTrailingDegree_X_pow, hp, add_zero, hcard, trailingCoeff_mul,
    trailingCoeff_X_pow, one_mul, hpc, hp0]
  simp [← mul_assoc, ← mul_pow, s]

/-- The generalized determinant of a positive semidefinite matrix is positive. -/
theorem PosSemidef.pseudoDet_pos {𝕜 : Type*} [RCLike 𝕜] {Q : Matrix ι ι 𝕜}
    (hQ : Q.PosSemidef) : 0 < pseudoDet Q := by
  rw [hQ.isHermitian.pseudoDet_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_pos]
  exact prod_pos fun i hi ↦ (hQ.eigenvalues_nonneg i).lt_of_ne (mem_filter.1 hi).2.symm

/-- The generalized determinant agrees with the determinant on nonsingular matrices. -/
theorem pseudoDet_eq_det {Q : Matrix ι ι R} (hQ : Q.det ≠ 0) : pseudoDet Q = Q.det := by
  have hc : Q.charpoly.coeff 0 ≠ 0 := by
    intro h
    apply hQ
    simp [Q.det_eq_sign_charpoly_coeff, h]
  rw [pseudoDet_def, natTrailingDegree_eq_zero.2 (Or.inr hc), Nat.sub_zero,
    trailingCoeff_eq_coeff_zero hc, ← Q.det_eq_sign_charpoly_coeff]

/-- **The two products of rectangular matrices have the same generalized determinant.** The nonzero
eigenvalues of `A B` and `B A` agree. -/
theorem pseudoDet_mul_comm {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix ι κ R)
    (B : Matrix κ ι R) : pseudoDet (A * B) = pseudoDet (B * A) := by
  nontriviality R
  have h := congrArg Polynomial.reverse (charpoly_mul_comm' A B)
  rw [reverse_X_pow_mul, reverse_X_pow_mul] at h
  rw [pseudoDet_def, pseudoDet_def, ← charpoly_natDegree_eq_dim (A * B),
    ← charpoly_natDegree_eq_dim (B * A), ← reverse_natDegree, ← reverse_natDegree,
    ← reverse_leadingCoeff, ← reverse_leadingCoeff, h]

end Matrix
