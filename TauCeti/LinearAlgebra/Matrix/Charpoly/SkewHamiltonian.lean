/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Determinant
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Polynomial

/-!
# Skew-Hamiltonian matrices have square characteristic polynomial

Let `Ω` be a skew-symmetric matrix with zero diagonal and unit determinant over a commutative ring
`R`, and let `A` be a matrix such that `Aᵀ * Ω` is again skew-symmetric with zero diagonal (a
*skew-Hamiltonian* matrix, in the language of numerical linear algebra). Then the characteristic
polynomial of `A` is the square of a monic polynomial.

The matrix `(X - A)ᵀ Ω = X Ω - Aᵀ Ω` over `R[X]` is skew-symmetric with zero diagonal, and its
determinant is `charpoly A · det Ω`. After ordering the index type, Cayley's identity
(`Matrix.pfaffian_sq`) writes this determinant as the square of the Pfaffian of `X Ω - Aᵀ Ω`, and
`det Ω` as the square of the Pfaffian of `Ω`, which is therefore a unit. The Pfaffian of the
pencil `X Ω - Aᵀ Ω` has degree at most half the size, with the Pfaffian of `Ω` as its coefficient
in that degree (`Polynomial.natDegree_pfaffian_X_add_C_le`,
`Polynomial.coeff_pfaffian_X_add_C_card_div_two`). Dividing it by the Pfaffian of `Ω` gives a
monic square root of `charpoly A`.

The basis-free form, for endomorphisms of a symplectic space, is in
`TauCeti.LinearAlgebra.BilinearForm.SelfAdjoint.Charpoly`.

## Main results

* `Matrix.exists_monic_charpoly_eq_sq_of_transpose_eq_neg_of_diag_eq_zero`: if `Ω` is
  skew-symmetric with zero diagonal and unit determinant, and `Aᵀ * Ω` is skew-symmetric with zero
  diagonal, then `A.charpoly = Q ^ 2` for a monic `Q`.

## References

* H. Faßbender, D. S. Mackey, N. Mackey, H. Xu, *Hamiltonian square roots of skew-Hamiltonian
  matrices*, Linear Algebra Appl. **287** (1999), 125–159.
-/

public section

open Polynomial

namespace Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- **A skew-Hamiltonian matrix has square characteristic polynomial.** Over a commutative ring,
if `Ω` is a skew-symmetric matrix with zero diagonal and unit determinant, and `Aᵀ * Ω` is
skew-symmetric with zero diagonal, then the characteristic polynomial of `A` is the square of a
monic polynomial. -/
theorem exists_monic_charpoly_eq_sq_of_transpose_eq_neg_of_diag_eq_zero {Ω A : Matrix ι ι R}
    (hΩ : Ωᵀ = -Ω) (hΩd : ∀ i, Ω i i = 0) (hdet : IsUnit Ω.det)
    (hA : (Aᵀ * Ω)ᵀ = -(Aᵀ * Ω)) (hAd : ∀ i, (Aᵀ * Ω) i i = 0) :
    ∃ Q : R[X], Q.Monic ∧ A.charpoly = Q ^ 2 := by
  -- The matrix `(X - A)ᵀ Ω = X Ω - Aᵀ Ω` over `R[X]` is skew-symmetric with zero diagonal, and
  -- its determinant is `charpoly A · det Ω`.
  let M : Matrix ι ι R[X] := (charmatrix A)ᵀ * Ω.map C
  have hM : M = (X : R[X]) • Ω.map C - (Aᵀ * Ω).map C := by
    simp only [M, charmatrix, RingHom.mapMatrix_apply, transpose_sub, sub_mul, Matrix.map_mul,
      transpose_map, scalar_apply, diagonal_transpose, smul_eq_diagonal_mul]
  have hMt : Mᵀ = -M := by
    rw [hM, transpose_sub, transpose_smul, transpose_map_of_transpose_eq_neg C hΩ,
      transpose_map_of_transpose_eq_neg C hA, smul_neg, neg_sub_neg, neg_sub]
  have hMd (i : ι) : M i i = 0 := by
    rw [hM, Matrix.sub_apply, Matrix.smul_apply, map_apply, map_apply, hΩd, hAd]
    simp
  have hdetM : M.det = A.charpoly * C Ω.det := by
    rw [Matrix.charpoly, det_mul, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  -- After ordering `ι`, the Pfaffian of `M` is a polynomial of degree at most `card ι / 2`
  -- whose coefficient of `X ^ (card ι / 2)` is the Pfaffian of `Ω`, a unit since `det Ω` is.
  let e := Fintype.equivFin ι
  let Ω' := Ω.submatrix e.symm e.symm
  have hΩ' : Ω'.pfaffian ^ 2 = Ω.det :=
    (pfaffian_sq Ω' (transpose_submatrix_of_transpose_eq_neg hΩ _) fun _ ↦ hΩd _).trans
      (det_submatrix_equiv_self _ _)
  obtain ⟨u, hu⟩ : IsUnit Ω'.pfaffian := isUnit_pow_iff two_ne_zero |>.1 (hΩ' ▸ hdet)
  have hPf : (M.submatrix e.symm e.symm).pfaffian ^ 2 = M.det :=
    (pfaffian_sq _ (transpose_submatrix_of_transpose_eq_neg hMt _) fun _ ↦ hMd _).trans
      (det_submatrix_equiv_self _ _)
  have hMe : M.submatrix e.symm e.symm =
      (X : R[X]) • Ω'.map C + (-(Aᵀ * Ω).submatrix e.symm e.symm).map C := by
    rw [hM]
    ext i j
    simp only [Ω', submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      map_apply, Matrix.neg_apply, map_neg, sub_eq_add_neg]
  -- So `C u⁻¹ * pfaffian M` is a monic square root of `charpoly A`.
  refine ⟨C ↑u⁻¹ * (M.submatrix e.symm e.symm).pfaffian,
    monic_of_natDegree_le_of_coeff_eq_one (Fintype.card (Fin (Fintype.card ι)) / 2)
      ((natDegree_C_mul_le _ _).trans ?_) ?_, ?_⟩
  · rw [hMe]
    exact natDegree_pfaffian_X_add_C_le _ _
  · rw [coeff_C_mul, hMe, coeff_pfaffian_X_add_C_card_div_two, ← hu, Units.inv_mul]
  · have h1 : (M.submatrix e.symm e.symm).pfaffian ^ 2 = A.charpoly * C (u : R) ^ 2 := by
      rw [hPf, hdetM, ← hΩ', ← hu, C_pow]
    have h2 : C (↑u⁻¹ : R) * C (u : R) = 1 := by rw [← C_mul, Units.inv_mul, C_1]
    linear_combination
      -C (↑u⁻¹ : R) ^ 2 * h1 - A.charpoly * (C (↑u⁻¹ : R) * C (u : R) + 1) * h2

end Matrix
