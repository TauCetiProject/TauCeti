/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.AlgebraicK1

/-!
# Higman's linearization of polynomial matrices in `K₁`

Let `φ : A[X] →+* B` be a ring homomorphism, for instance the identity of `A[X]` or the inclusion
of `A[X]` in the Laurent polynomial ring. An invertible matrix over `B` which is the image under
`φ` of a polynomial matrix has the same class in `K₁(B)` as the image of a polynomial matrix, in
general a larger one, whose entries have degree at most one
(`TauCeti.AlgebraicK1.exists_natDegree_le_one_and_mk_eq_mkOfFintype`). The coefficient ring `A` need
not be commutative.

This is Higman's trick. If the entries of `P` have degree at most `d + 2`, write their top terms as
`G X` with `G` of degree `d + 1`. Row and column operations turn `P ⊕ 1` into the block matrix with
rows `(P - G X, G)` and `(-X, 1)`, whose entries have degree at most `d + 1`.

## References

* G. Higman, *The units of group-rings*, Proc. London Math. Soc. (2) 46 (1940), 231–248.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, §3 (Higman's trick).
-/

public section

open Matrix Polynomial

namespace TauCeti.AlgebraicK1

variable {A B : Type*} [Ring A] [Ring B] (φ : A[X] →+* B)

/-- One step of Higman's trick: a matrix over `B` which is the image of a polynomial matrix of
degree at most `d + 2` has the same class as an image of a larger one of degree at most `d + 1`. -/
private theorem exists_natDegree_le_add_one_and_mkOfFintype_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] (d : ℕ) (P : Matrix ι ι A[X]) (U : GL ι B)
    (hU : (U : Matrix ι ι B) = P.map φ) (hP : ∀ i j, (P i j).natDegree ≤ d + 2) :
    ∃ (P' : Matrix (ι ⊕ ι) (ι ⊕ ι) A[X]) (U' : GL (ι ⊕ ι) B),
      (U' : Matrix (ι ⊕ ι) (ι ⊕ ι) B) = P'.map φ ∧ (∀ i j, (P' i j).natDegree ≤ d + 1) ∧
        mkOfFintype B (ι ⊕ ι) U' = mkOfFintype B ι U := by
  -- Split off the top coefficients as `G * X`, and clear them with the off-diagonal blocks.
  let G : Matrix ι ι A[X] := P.map fun p ↦ monomial (d + 1) (p.coeff (d + 2))
  let D : Matrix ι ι A[X] := diagonal fun _ ↦ X
  refine ⟨fromBlocks (P - G * D) G (-D) 1,
    upperBlockGL (G.map φ) * fromBlocksGL (U, 1) * lowerBlockGL (-D.map φ), ?_, ?_, ?_⟩
  · have hone : (1 : Matrix ι ι A[X]).map φ = 1 := Matrix.map_one φ (map_zero φ) (map_one φ)
    have hsub : (P - G * D).map φ = P.map φ - G.map φ * D.map φ := by
      rw [Matrix.map_sub φ (map_sub φ), Matrix.map_mul]
    have hneg : (-D).map φ = -D.map φ := Matrix.map_neg φ (map_neg φ) D
    simp [fromBlocks_multiply, fromBlocks_map, hU, hone, hsub, hneg, ← sub_eq_add_neg]
  · have hX : ∀ i j, (D i j).natDegree ≤ d + 1 := fun i j ↦ by
      obtain rfl | hij := eq_or_ne i j
      · simpa [D] using natDegree_X_le.trans (by omega)
      · simp [D, hij]
    rintro (i | i) (j | j)
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      have hGD : (G * D) i j = monomial (d + 2) ((P i j).coeff (d + 2)) := by
        simp [G, D, monomial_mul_X]
      rw [fromBlocks_apply₁₁, Matrix.sub_apply, hGD, coeff_sub]
      obtain rfl | h := eq_or_ne k (d + 2)
      · rw [coeff_monomial_same, sub_self]
      · rw [coeff_monomial_of_ne _ h, coeff_eq_zero_of_natDegree_lt ((hP i j).trans_lt (by omega)),
          sub_zero]
    · exact natDegree_monomial_le _
    · simpa using hX i j
    · rw [fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs <;> simp
  · rw [map_mul, map_mul, MonoidHom.mem_ker.1 (elementarySubgroup_le_ker_mkOfFintype
        (upperBlockGL_mem_elementarySubgroup _)), MonoidHom.mem_ker.1
        (elementarySubgroup_le_ker_mkOfFintype (lowerBlockGL_mem_elementarySubgroup _)),
      mkOfFintype_fromBlocksGL, map_one, one_mul, mul_one, mul_one]

/-- **Higman's linearization.** An invertible matrix over `B` which is the image of a polynomial
matrix under a ring homomorphism `φ : A[X] →+* B` has the same class in `K₁(B)` as the image of a
polynomial matrix with entries of degree at most one. -/
theorem exists_natDegree_le_one_and_mk_eq_mkOfFintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι A[X]) (U : GL ι B) (hU : (U : Matrix ι ι B) = P.map φ) :
    ∃ (n : ℕ) (P' : Matrix (Fin n) (Fin n) A[X]) (U' : GL (Fin n) B),
      (U' : Matrix (Fin n) (Fin n) B) = P'.map φ ∧ (∀ i j, (P' i j).natDegree ≤ 1) ∧
        mk B n U' = mkOfFintype B ι U := by
  obtain ⟨d, hd⟩ : ∃ d, ∀ i j, (P i j).natDegree ≤ d :=
    ⟨Finset.univ.sup fun p : ι × ι ↦ (P p.1 p.2).natDegree, fun i j ↦
      Finset.le_sup (f := fun p : ι × ι ↦ (P p.1 p.2).natDegree) (Finset.mem_univ (i, j))⟩
  induction d using Nat.strong_induction_on generalizing ι with
  | _ d ih =>
    obtain hd1 | ⟨d, rfl⟩ : d ≤ 1 ∨ ∃ e, d = e + 2 :=
      (le_or_gt d 1).imp_right fun h ↦ ⟨d - 2, by omega⟩
    · let e := Fintype.equivFin ι
      exact ⟨_, P.submatrix e.symm e.symm, e.reindexGL B U, by simp [hU, Matrix.submatrix_map],
        fun i j ↦ (hd _ _).trans hd1, mk_reindexGL_eq_mkOfFintype e U⟩
    · obtain ⟨P', U', hU', hP', h⟩ :=
        exists_natDegree_le_add_one_and_mkOfFintype_eq φ d P U hU hd
      exact h ▸ ih (d + 1) (by omega) P' U' hU' hP'

end TauCeti.AlgebraicK1
