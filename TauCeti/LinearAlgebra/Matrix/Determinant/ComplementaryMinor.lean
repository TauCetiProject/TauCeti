/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Jacobi's complementary-minor identity

Let `A` and `B` be mutually inverse square matrices, `A * B = 1`. Jacobi's theorem says that a
minor of `A` is, up to sign and the factor `det A`, the *complementary* minor of `B`: the one on
the rows and the columns that the minor of `A` leaves out, with the roles of rows and columns
exchanged.

The index bookkeeping is carried here by a splitting of the index type as a sum `m ⊕ p` together
with two permutations `σ` and `τ`: the minor of `A` sits on the rows `τ (p)` and the columns
`σ (p)`, and its complementary minor of `B` on the rows `σ (m)` and the columns `τ (m)`. The sign
of the identity is then exactly the product of the signs of the two permutations, with no further
combinatorial factor, and no pair of index subsets has to be ordered. Choosing the permutations to
enumerate a subset and its complement in increasing order recovers the classical statement for
index sets.

## Why this file

Tau Ceti already has the `h`--`e` duality `TauCeti.hsymmToeplitz_mul_esymmToeplitz`, saying that
the Toeplitz matrices of the complete homogeneous and the signed elementary symmetric polynomials
are inverse to one another. Jacobi's identity is what turns that duality into the dual (transpose)
Jacobi--Trudi formula, by matching a minor of one Toeplitz matrix with the complementary minor of
the other; `TauCeti.det_submatrix_hsymmToeplitz` in
`TauCeti/RingTheory/MvPolynomial/Symmetric/Complete/ToeplitzMinor.lean` is that match.

The identity is independent of `TauCeti.Matrix.det_sumElim_eq_det_mul` in
`TauCeti/LinearAlgebra/Matrix/Determinant/SumElim.lean`, which compares the determinant of a fixed
family of rows followed by a varying one with a determinant of pairings; that statement is about
the Plücker coordinates of a subspace and of its orthogonal complement, and has no inverse pair of
matrices in it.

## Main results

* `Matrix.det_submatrix_inr_eq_sign_mul_det_mul_det_submatrix_inl`: **Jacobi's
  complementary-minor identity**, for an index type presented as a sum.
* `Matrix.GeneralLinearGroup.det_toBlocks₁₁`: the case of trivial permutations for an invertible
  matrix, `det g₁₁ = det (g⁻¹)₂₂ * det g`.
* `Matrix.det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl`: the same identity
  for an arbitrary index type, split by a chosen equivalence with a sum.
* `Matrix.det_submatrix_comp_inr_eq_sign_mul_det_submatrix_comp_inl_of_det_eq_one`: the form the
  identity takes for a pair of inverse matrices of determinant one.
* `Matrix.det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl_nonsing_inv`: the
  form it takes for a matrix and its nonsingular inverse.
* `Matrix.principalMinor_compl_eq_det_mul_principalMinor_of_mul_eq_one` and
  `Matrix.principalMinor_compl_eq_det_mul_principalMinor_nonsing_inv`: Jacobi's complementary
  principal-minor identity for a subset `s` and its complement `sᶜ`.

The form it takes for the part of the Leibniz expansion of `det A` made of the permutations sending
prescribed rows to prescribed columns is
`Matrix.restrictedLeibnizSum_eq_det_mul_det_submatrix_nonsing_inv` in
`TauCeti/LinearAlgebra/Matrix/Determinant/RestrictedLeibniz.lean`.

## References

* C. G. J. Jacobi, *De formatione et proprietatibus determinantium*, Journal fuer die reine und
  angewandte Mathematik 22 (1841), 285-318.
* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2, Example 3, and Section 3, formula (3.5), where the identity is applied to the
  Toeplitz matrices of `h` and `e`.
-/

public section

open Equiv

namespace Matrix

variable {m p n R : Type*} [CommRing R] [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]

/-- **Jacobi's complementary-minor identity.** For mutually inverse matrices `A` and `B` indexed
by `m ⊕ p`, and permutations `σ`, `τ` of that index type, the minor of `A` on the rows `τ (p)` and
the columns `σ (p)` is `det A` times the complementary minor of `B`, the one on the rows `σ (m)`
and the columns `τ (m)`, signed by `σ` and `τ`.

For `p` empty both sides read `det A * det B = 1`, and for `m` empty they read `det A = det A`;
the content is in between. -/
theorem det_submatrix_inr_eq_sign_mul_det_mul_det_submatrix_inl
    (A B : Matrix (m ⊕ p) (m ⊕ p) R) (hAB : A * B = 1) (σ τ : Perm (m ⊕ p)) :
    (A.submatrix (⇑τ ∘ Sum.inr) (⇑σ ∘ Sum.inr)).det =
      ((Perm.sign σ : ℤ) : R) * ((Perm.sign τ : ℤ) : R) * A.det *
        (B.submatrix (⇑σ ∘ Sum.inl) (⇑τ ∘ Sum.inl)).det := by
  -- Everything comes from one auxiliary matrix `Q`. In the columns that `τ` takes from `m` it
  -- repeats the corresponding columns of `B`; in the columns that `τ` takes from `p` it carries
  -- the standard basis vector at the matching `σ`-image. Read through `σ` and `τ`, the matrix `Q`
  -- is block triangular with an identity block, so its determinant is the minor of `B` on the
  -- rows `σ (m)` and the columns `τ (m)`, up to the two signs. Multiplying by `A` collapses the
  -- first group of columns, because `A * B = 1` there, and turns the second group into columns
  -- of `A`: read through `τ` on both sides, `A * Q` is block triangular the other way round, with
  -- determinant the complementary minor of `A` on the rows `τ (p)` and the columns `σ (p)`.
  -- Comparing the two evaluations of `det (A * Q) = det A * det Q` is the identity.
  classical
  set Q : Matrix (m ⊕ p) (m ⊕ p) R := of fun x y =>
    Sum.elim (fun _ : m => B x y) (fun i : p => if x = σ (Sum.inr i) then 1 else 0) (τ.symm y)
    with hQ
  -- Read through `σ` and `τ`, the matrix `Q` is block lower triangular.
  have hQblocks : Q.submatrix σ τ =
      fromBlocks (B.submatrix (⇑σ ∘ Sum.inl) (⇑τ ∘ Sum.inl)) 0
        (B.submatrix (⇑σ ∘ Sum.inr) (⇑τ ∘ Sum.inl)) 1 := by
    ext u v
    rcases u with u | u <;> rcases v with v | v <;> simp [hQ, Matrix.one_apply]
  have hdetQ : Q.det = ((Perm.sign τ : ℤ) : R) *
      (((Perm.sign σ : ℤ) : R) * (B.submatrix (⇑σ ∘ Sum.inl) (⇑τ ∘ Sum.inl)).det) := by
    have hback : Q = ((Q.submatrix σ τ).submatrix ⇑σ.symm id).submatrix id ⇑τ.symm := by
      simp [submatrix_submatrix]
    rw [hback, det_permute', det_permute, hQblocks,
      det_fromBlocks_zero₁₂, det_one, mul_one, Perm.sign_symm, Perm.sign_symm]
  -- Multiplying by `A` collapses the columns carrying `B` and exposes columns of `A`.
  have hcol₁ : ∀ (x : m ⊕ p) (j : m),
      (A * Q) x (τ (Sum.inl j)) = if x = τ (Sum.inl j) then 1 else 0 := by
    intro x j
    have hcolQ : ∀ z : m ⊕ p, Q z (τ (Sum.inl j)) = B z (τ (Sum.inl j)) := by
      intro z; simp [hQ]
    simp only [Matrix.mul_apply, hcolQ]
    rw [← Matrix.mul_apply, hAB, Matrix.one_apply]
  have hcol₂ : ∀ (x : m ⊕ p) (i : p), (A * Q) x (τ (Sum.inr i)) = A x (σ (Sum.inr i)) := by
    intro x i
    have hcolQ : ∀ z : m ⊕ p, Q z (τ (Sum.inr i)) = if z = σ (Sum.inr i) then 1 else 0 := by
      intro z; simp [hQ]
    simp [Matrix.mul_apply, hcolQ]
  have hAQblocks : (A * Q).submatrix τ τ =
      fromBlocks 1 (A.submatrix (⇑τ ∘ Sum.inl) (⇑σ ∘ Sum.inr)) 0
        (A.submatrix (⇑τ ∘ Sum.inr) (⇑σ ∘ Sum.inr)) := by
    ext u v
    rcases u with u | u <;> rcases v with v | v <;> simp [hcol₁, hcol₂, Matrix.one_apply]
  have hdetA : (A.submatrix (⇑τ ∘ Sum.inr) (⇑σ ∘ Sum.inr)).det = A.det * Q.det := by
    have hdet := congrArg det hAQblocks
    rw [det_submatrix_equiv_self, det_mul, det_fromBlocks_zero₂₁,
      det_one, one_mul] at hdet
    exact hdet.symm
  -- The two evaluations of `det (A * Q)` meet.
  rw [hdetA, hdetQ]
  ring

/-- **Complementary minors of an invertible matrix.** The upper left block of `g` has determinant
`det g` times the determinant of the lower right block of `g⁻¹`: the case of trivial permutations
of `Matrix.det_submatrix_inr_eq_sign_mul_det_mul_det_submatrix_inl`. -/
theorem GeneralLinearGroup.det_toBlocks₁₁ (g : GL (m ⊕ p) R) :
    g.val.toBlocks₁₁.det = g⁻¹.val.toBlocks₂₂.det * g.val.det := by
  have h := det_submatrix_inr_eq_sign_mul_det_mul_det_submatrix_inl _ _ (Units.inv_mul g) 1 1
  simp only [Equiv.Perm.sign_one, Equiv.Perm.coe_one, Function.id_comp, Units.val_one,
    Int.cast_one, one_mul] at h
  rw [toBlocks₁₁_eq_submatrix, toBlocks₂₂_eq_submatrix, h, mul_right_comm, ← det_mul,
    Units.inv_mul, det_one, one_mul]

/-- **Jacobi's complementary-minor identity** for an arbitrary index type `n`, split into two
groups of indices by an equivalence `e : m ⊕ p ≃ n`. -/
theorem det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl
    [Fintype n] [DecidableEq n] (A B : Matrix n n R) (hAB : A * B = 1) (e : m ⊕ p ≃ n)
    (σ τ : Perm n) :
    (A.submatrix (⇑τ ∘ ⇑e ∘ Sum.inr) (⇑σ ∘ ⇑e ∘ Sum.inr)).det =
      ((Perm.sign σ : ℤ) : R) * ((Perm.sign τ : ℤ) : R) * A.det *
        (B.submatrix (⇑σ ∘ ⇑e ∘ Sum.inl) (⇑τ ∘ ⇑e ∘ Sum.inl)).det := by
  have hAB' : A.submatrix e e * B.submatrix e e = 1 := by
    rw [submatrix_mul_equiv A B _ e _, hAB, submatrix_one_equiv]
  have key := det_submatrix_inr_eq_sign_mul_det_mul_det_submatrix_inl (A.submatrix e e)
    (B.submatrix e e) hAB' (e.symm.permCongr σ) (e.symm.permCongr τ)
  simpa [submatrix_submatrix, Function.comp_def, Equiv.permCongr_apply] using key

/-- Jacobi's complementary-minor identity for a pair of inverse matrices of determinant one: a
minor of `A` and the complementary minor of `B` agree up to the signs of the two permutations. -/
theorem det_submatrix_comp_inr_eq_sign_mul_det_submatrix_comp_inl_of_det_eq_one
    [Fintype n] [DecidableEq n] (A B : Matrix n n R) (hAB : A * B = 1) (hA : A.det = 1)
    (e : m ⊕ p ≃ n) (σ τ : Perm n) :
    (A.submatrix (⇑τ ∘ ⇑e ∘ Sum.inr) (⇑σ ∘ ⇑e ∘ Sum.inr)).det =
      ((Perm.sign σ : ℤ) : R) * ((Perm.sign τ : ℤ) : R) *
        (B.submatrix (⇑σ ∘ ⇑e ∘ Sum.inl) (⇑τ ∘ ⇑e ∘ Sum.inl)).det := by
  rw [det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl A B hAB e σ τ, hA, mul_one]

/-- Jacobi's complementary-minor identity written with the nonsingular inverse: for a matrix with
invertible determinant, a minor of the matrix is read off the complementary minor of its
inverse. -/
theorem det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl_nonsing_inv
    [Fintype n] [DecidableEq n] (A : Matrix n n R) (hA : IsUnit A.det) (e : m ⊕ p ≃ n)
    (σ τ : Perm n) :
    (A.submatrix (⇑τ ∘ ⇑e ∘ Sum.inr) (⇑σ ∘ ⇑e ∘ Sum.inr)).det =
      ((Perm.sign σ : ℤ) : R) * ((Perm.sign τ : ℤ) : R) * A.det *
        (A⁻¹.submatrix (⇑σ ∘ ⇑e ∘ Sum.inl) (⇑τ ∘ ⇑e ∘ Sum.inl)).det :=
  det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl A A⁻¹
    (mul_nonsing_inv A hA) e σ τ

/-- **Jacobi's complementary principal-minor identity.** For mutually inverse matrices `A` and `B`
(`A * B = 1`), the principal minor of `A` on the complement `sᶜ` of a subset `s` equals `det A`
times the principal minor of `B` on `s`. -/
theorem principalMinor_compl_eq_det_mul_principalMinor_of_mul_eq_one
    [Fintype n] [DecidableEq n] (A B : Matrix n n R) (hAB : A * B = 1) (s : Finset n) :
    A.principalMinor sᶜ = A.det * B.principalMinor s := by
  let e : {a // a ∈ s} ⊕ {a // a ∈ sᶜ} ≃ n :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun a ↦ Finset.mem_compl)).trans
      (Equiv.sumCompl (· ∈ s))
  have h := det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl A B hAB e 1 1
  simp only [Equiv.Perm.sign_one, Equiv.Perm.coe_one, Function.id_comp, Units.val_one,
    Int.cast_one, one_mul] at h
  have hinl : (⇑e ∘ Sum.inl : {a // a ∈ s} → n) = Subtype.val := by
    ext x; simp [e]
  have hinr : (⇑e ∘ Sum.inr : {a // a ∈ sᶜ} → n) = Subtype.val := by
    ext x; simp [e]
  rw [principalMinor_def, principalMinor_def, ← hinl, ← hinr]
  exact h

/-- **Jacobi's complementary principal-minor identity** written with the nonsingular inverse: for a
matrix with invertible determinant, `A.principalMinor sᶜ = A.det * A⁻¹.principalMinor s`. -/
theorem principalMinor_compl_eq_det_mul_principalMinor_nonsing_inv
    [Fintype n] [DecidableEq n] (A : Matrix n n R) (hA : IsUnit A.det) (s : Finset n) :
    A.principalMinor sᶜ = A.det * A⁻¹.principalMinor s :=
  principalMinor_compl_eq_det_mul_principalMinor_of_mul_eq_one A A⁻¹ (mul_nonsing_inv A hA) s

end Matrix
