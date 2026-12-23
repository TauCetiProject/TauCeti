/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Feedback
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# The Kalman controllability decomposition

Over a field `K`, every pair `(A, B)` with state matrix `A : Matrix n n K` and input matrix
`B : Matrix n m K` splits into a controllable part and a part that no input reaches. Take as the
first `r` new coordinate vectors a basis of the reachable subspace `Matrix.reachableSubspace A B`,
of dimension `r`, and complete it by `s` lifts of a basis of the quotient by the reachable
subspace (`Module.Basis.sumQuot`). The reachable subspace is `A`-invariant and contains the
columns of `B`, so in the new coordinates

* `A` becomes block upper triangular, `fromBlocks A₁₁ A₁₂ 0 A₂₂`,
* `B` becomes `fromRows B₁ 0`,

and the pair `(A₁₁, B₁)` is controllable. In particular the characteristic polynomial of `A` is
the product of those of `A₁₁` and `A₂₂`; the eigenvalues of `A₂₂` are called the uncontrollable
modes of the pair. Every closed loop `A + B * F` is block upper triangular in the same
coordinates, with the same lower diagonal block `A₂₂`, so state feedback cannot move the
uncontrollable modes.

## Main results

* `Matrix.exists_kalmanDecomposition`: the Kalman controllability decomposition.
* `Matrix.exists_projection_of_reindex_eq_fromBlocks`: over any semiring, the block equations
  imply that there is a split surjection onto the second block's state space that intertwines
  `A` with `A₂₂` and annihilates `B`.
* `Matrix.reindex_units_conj_add_mul_eq_fromBlocks`,
  `Matrix.charpoly_add_mul_eq_of_reindex_eq_fromBlocks`: in such coordinates every closed loop
  `A + B * F` is block upper triangular with lower diagonal block `A₂₂`, so `charpoly A₂₂` divides
  its characteristic polynomial.
* `Matrix.exists_monic_dvd_charpoly_add_mul`: the uncontrollable modes are fixed by feedback.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998: Lemma 3.3.3 and Lemma/Exercise 3.3.4 (p. 93).
* R. E. Kalman, *Mathematical description of linear dynamical systems*, J. SIAM Control Ser. A
  **1** (1963), 152–192.
-/

public section

open Module Polynomial

namespace Matrix

variable {K : Type*} {n m ι ι' : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Field K]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- A basis of `n → K`, indexed by `Fin r ⊕ Fin s`, adapted to the reachable subspace: its first
`r` vectors, which are the first columns of `Q`, span the reachable subspace of `(A, B)`, of
dimension `r`, and `Q'` is the inverse matrix, which sends a vector to its coordinates. In these
coordinates `A` is block upper triangular and the rows of `B` beyond the first `r` vanish. -/
private theorem exists_toBlocks₂₁_eq_zero (A : Matrix n n K) (B : Matrix n m K) :
    ∃ (r s : ℕ) (Q : Matrix n (Fin r ⊕ Fin s) K) (Q' : Matrix (Fin r ⊕ Fin s) n K),
      r = finrank K (reachableSubspace A B) ∧ Nonempty (Fin r ⊕ Fin s ≃ n) ∧ Q * Q' = 1 ∧
        Q' * Q = 1 ∧ (Q' * A * Q).toBlocks₂₁ = 0 ∧ (Q' * B).toRows₂ = 0 := by
  classical
  set W := reachableSubspace A B
  -- `v` extends a basis of `W` by lifts of a basis of the quotient by `W`, so the vectors of `W`
  -- have no coordinates in the second block (`Module.Basis.sumQuot_repr_inr_of_mem`).
  let v := Basis.sumQuot (finBasis K W) (finBasis K ((n → K) ⧸ W))
  have hv_inl (a) : v (Sum.inl a) ∈ W := by simp [v]
  refine ⟨_, _, (Pi.basisFun K n).toMatrix v, v.toMatrix (Pi.basisFun K n), rfl,
    ⟨v.indexEquiv (Pi.basisFun K n)⟩, Basis.toMatrix_mul_toMatrix_flip _ _,
    Basis.toMatrix_mul_toMatrix_flip _ _, ?_, ?_⟩
  · ext a b
    rw [Matrix.mul_assoc, basis_toMatrix_basisFun_mul]
    refine Basis.sumQuot_repr_inr_of_mem _ _ _ ?_ a
    rw [col_mul_eq_mulVec_col]
    exact mulVec_mem_reachableSubspace_of_mem (hv_inl b)
  · ext a j
    rw [basis_toMatrix_basisFun_mul]
    refine Basis.sumQuot_repr_inr_of_mem _ _ _ ?_ a
    rw [← mulVec_single_one]
    exact mulVec_mem_reachableSubspace _

/-- Let `Q : Matrix n (ι ⊕ ι') K` and `Q'` be mutually inverse, so that `Q' A Q` and `Q' B` are
`A` and `B` in the coordinates given by the columns of `Q`. If these are block upper triangular,
then the first block of columns of `Q` spans an `A`-invariant subspace containing the columns of
`B`; when its dimension `Fintype.card ι` is that of the reachable subspace, the leading block
pair is controllable. -/
private theorem isControllable_toBlocks₁₁ {A : Matrix n n K} {B : Matrix n m K}
    {Q : Matrix n (ι ⊕ ι') K} {Q' : Matrix (ι ⊕ ι') n K} (hQQ' : Q * Q' = 1) (hQ'Q : Q' * Q = 1)
    (hA : (Q' * A * Q).toBlocks₂₁ = 0) (hB : (Q' * B).toRows₂ = 0)
    (hr : finrank K (reachableSubspace A B) = Fintype.card ι) :
    IsControllable (Q' * A * Q).toBlocks₁₁ (Q' * B).toRows₁ := by
  have hAQ : A * Q.toCols₁ = Q.toCols₁ * (Q' * A * Q).toBlocks₁₁ := by
    have h : A * Q = Q * (Q' * A * Q) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ', Matrix.one_mul]
    rw [← fromBlocks_toBlocks (Q' * A * Q), hA, ← fromCols_toCols Q, mul_fromCols,
      fromCols_mul_fromBlocks] at h
    simpa using congrArg toCols₁ h
  have hBQ : Q.toCols₁ * (Q' * B).toRows₁ = B := by
    have h : Q * (Q' * B) = B := by rw [← Matrix.mul_assoc, hQQ', Matrix.one_mul]
    rwa [← fromRows_toRows (Q' * B), hB, ← fromCols_toCols Q, fromCols_mul_fromRows,
      Matrix.mul_zero, add_zero] at h
  -- The first block of rows of `Q'` is a left inverse of the first block of columns of `Q`.
  have hQ₁ : Function.Injective Q.toCols₁.mulVecLin := by
    have h : Q'.toRows₁ * Q.toCols₁ = 1 := by
      rw [← fromRows_toRows Q', ← fromCols_toCols Q, fromRows_mul_fromCols, ← fromBlocks_one,
        fromBlocks_inj] at hQ'Q
      exact hQ'Q.1
    intro x y hxy
    simpa [mulVec_mulVec, h] using congrArg (Q'.toRows₁ *ᵥ ·) hxy
  rw [isControllable_iff]
  refine Submodule.eq_top_of_finrank_eq ?_
  have hmap := reachableSubspace_mul_of_mul_eq (Q' * B).toRows₁ hAQ
  rw [hBQ] at hmap
  rw [finrank_fintype_fun_eq_card, ← hr, hmap]
  exact (Submodule.equivMapOfInjective _ hQ₁ _).finrank_eq

/-- **The Kalman controllability decomposition.** Over a field, there are a bijection
`e : Fin r ⊕ Fin s ≃ n` and an invertible `P` such that `P⁻¹ A P` and `P⁻¹ B`, reindexed along
`e`, are `fromBlocks A₁₁ A₁₂ 0 A₂₂` and `fromRows B₁ 0`, where `r` is the dimension of the
reachable subspace of `(A, B)` and `(A₁₁, B₁)` is controllable. The characteristic polynomial of
`A` is then the product of those of `A₁₁` and `A₂₂` (Sontag, Lemma 3.3.3 and
Lemma/Exercise 3.3.4). -/
theorem exists_kalmanDecomposition (A : Matrix n n K) (B : Matrix n m K) :
    ∃ (r s : ℕ) (e : Fin r ⊕ Fin s ≃ n) (P : (Matrix n n K)ˣ) (A₁₁ : Matrix (Fin r) (Fin r) K)
      (A₁₂ : Matrix (Fin r) (Fin s) K) (A₂₂ : Matrix (Fin s) (Fin s) K)
      (B₁ : Matrix (Fin r) m K),
      r = finrank K (reachableSubspace A B) ∧
      reindex e.symm e.symm ((↑P⁻¹ : Matrix n n K) * A * (P : Matrix n n K)) =
        fromBlocks A₁₁ A₁₂ 0 A₂₂ ∧
      reindex e.symm (Equiv.refl m) ((↑P⁻¹ : Matrix n n K) * B) = fromRows B₁ 0 ∧
      IsControllable A₁₁ B₁ ∧ A.charpoly = A₁₁.charpoly * A₂₂.charpoly := by
  obtain ⟨r, s, Q, Q', hr, ⟨e⟩, hQQ', hQ'Q, hA, hB⟩ := exists_toBlocks₂₁_eq_zero A B
  -- The change of coordinates `P` is `Q` with its columns relabelled along `e`.
  let P : (Matrix n n K)ˣ :=
    ⟨Q.submatrix id e.symm, Q'.submatrix e.symm id,
      by rw [submatrix_mul_equiv, hQQ', submatrix_id_id],
      (submatrix_mul_equiv Q' Q e.symm (.refl n) e.symm).trans
        (by rw [hQ'Q, submatrix_one_equiv])⟩
  have hP : (P : Matrix n n K) = Q.submatrix id e.symm := rfl
  have hPinv : (↑P⁻¹ : Matrix n n K) = Q'.submatrix e.symm id := rfl
  have hPA : reindex e.symm e.symm ((↑P⁻¹ : Matrix n n K) * A * (P : Matrix n n K)) =
      Q' * A * Q := by
    rw [hP, hPinv, reindex_apply, ← submatrix_mul_equiv _ _ _ (.refl n),
      ← submatrix_mul_equiv _ _ _ (.refl n)]
    simp
  have hPB : reindex e.symm (Equiv.refl m) ((↑P⁻¹ : Matrix n n K) * B) = Q' * B := by
    rw [hPinv, reindex_apply, ← submatrix_mul_equiv _ _ _ (.refl n)]
    simp
  set M := Q' * A * Q
  have hblocks : fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 M.toBlocks₂₂ = M := by
    rw [← hA, fromBlocks_toBlocks]
  have hrows : fromRows (Q' * B).toRows₁ 0 = Q' * B := by rw [← hB, fromRows_toRows]
  refine ⟨r, s, e, P, _, _, _, _, hr, hPA.trans hblocks.symm, hPB.trans hrows.symm,
    isControllable_toBlocks₁₁ hQQ' hQ'Q hA hB (by rw [Fintype.card_fin, hr]), ?_⟩
  rw [← charpoly_fromBlocks_zero₂₁, hblocks, ← hPA, charpoly_reindex, coe_units_inv,
    charpoly_units_conj']

/-! ### Closed loops in Kalman coordinates -/

section ClosedLoop

variable {R : Type*} {ι₁ ι₂ : Type*}

section Semiring

variable [Semiring R] {A : Matrix n n R} {B : Matrix n m R}
  {e : ι₁ ⊕ ι₂ ≃ n} {P : (Matrix n n R)ˣ} {A₁₁ : Matrix ι₁ ι₁ R} {A₁₂ : Matrix ι₁ ι₂ R}
  {A₂₂ : Matrix ι₂ ι₂ R} {B₁ : Matrix ι₁ m R}

omit [Fintype m] in
/-- In Kalman coordinates there exists a split surjection onto the second block's state
space that intertwines `A` with `A₂₂` and annihilates the input matrix. -/
theorem exists_projection_of_reindex_eq_fromBlocks [Fintype ι₂] [DecidableEq ι₂]
    (hA : reindex e.symm e.symm ((↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R)) =
      fromBlocks A₁₁ A₁₂ 0 A₂₂)
    (hB : reindex e.symm (Equiv.refl m) ((↑P⁻¹ : Matrix n n R) * B) = fromRows B₁ 0) :
    ∃ (Q : Matrix ι₂ n R) (S : Matrix n ι₂ R), Q * S = 1 ∧ Q * A = A₂₂ * Q ∧ Q * B = 0 := by
  classical
  let : Fintype ι₁ := Fintype.ofInjective _ (e.injective.comp Sum.inl_injective)
  let U := (↑P⁻¹ : Matrix n n R).submatrix e id
  let V := (P : Matrix n n R).submatrix id e
  have hUV : U * V = 1 := submatrix_mul_submatrix_eq_one e.injective (Units.inv_mul P)
  have hVU : V * U = 1 := by simp [V, U, submatrix_mul_equiv]
  have hUA : U * A * V = fromBlocks A₁₁ A₁₂ 0 A₂₂ := by
    simpa only [U, V, submatrix_mul_mul_submatrix, reindex_apply, Equiv.symm_symm] using hA
  have hUB : U * B = fromRows B₁ 0 := by
    simpa [U, reindex_apply, submatrix_mul _ _ _ id _ Function.bijective_id] using hB
  -- In the new coordinates the second block of rows is selected by [0, I].
  let D := fromCols (0 : Matrix ι₂ ι₁ R) (1 : Matrix ι₂ ι₂ R)
  refine ⟨D * U, V * fromRows 0 1, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hUV, Matrix.one_mul]
    simp [D, fromCols_mul_fromRows]
  · have hD : D * (U * A * V) = A₂₂ * D := by
      rw [hUA]
      simp [D, fromCols_mul_fromBlocks]
    simpa only [Matrix.mul_assoc, hVU, Matrix.mul_one] using congrArg (· * U) hD
  · rw [Matrix.mul_assoc, hUB]
    simp [D, fromCols_mul_fromRows]

/-- In coordinates `P` and `e` where `A` is block upper triangular and `B` vanishes on the second
block of rows, as in the Kalman decomposition, every closed loop `A + B * F` is block upper
triangular with the same lower diagonal block `A₂₂`; here `fromCols G₁ G₂` is `F * P` reindexed
along `e`. -/
theorem reindex_units_conj_add_mul_eq_fromBlocks
    (hA : reindex e.symm e.symm ((↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R)) =
      fromBlocks A₁₁ A₁₂ 0 A₂₂)
    (hB : reindex e.symm (Equiv.refl m) ((↑P⁻¹ : Matrix n n R) * B) = fromRows B₁ 0)
    {F : Matrix m n R} {G₁ : Matrix m ι₁ R} {G₂ : Matrix m ι₂ R}
    (hF : reindex (Equiv.refl m) e.symm (F * (P : Matrix n n R)) = fromCols G₁ G₂) :
    reindex e.symm e.symm ((↑P⁻¹ : Matrix n n R) * (A + B * F) * (P : Matrix n n R)) =
      fromBlocks (A₁₁ + B₁ * G₁) (A₁₂ + B₁ * G₂) 0 A₂₂ := by
  have h : reindex e.symm e.symm ((↑P⁻¹ : Matrix n n R) * (A + B * F) * (P : Matrix n n R)) =
      reindex e.symm e.symm ((↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R)) +
        reindex e.symm (Equiv.refl m) ((↑P⁻¹ : Matrix n n R) * B) *
          reindex (Equiv.refl m) e.symm (F * (P : Matrix n n R)) := by
    simp only [reindex_apply, submatrix_mul_equiv, submatrix_add, Pi.add_apply, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc]
  rw [h, hA, hB, hF, fromRows_mul_fromCols, fromBlocks_add]
  simp only [Matrix.zero_mul, add_zero]

end Semiring

section CommRing

variable [CommRing R] {A : Matrix n n R} {B : Matrix n m R}
  {e : ι₁ ⊕ ι₂ ≃ n} {P : (Matrix n n R)ˣ} {A₁₁ : Matrix ι₁ ι₁ R} {A₁₂ : Matrix ι₁ ι₂ R}
  {A₂₂ : Matrix ι₂ ι₂ R} {B₁ : Matrix ι₁ m R}

/-- In coordinates `P` and `e` where `A` is block upper triangular and `B` vanishes on the second
block of rows, the characteristic polynomial of every closed loop `A + B * F` is that of
`A₁₁ + B₁ * G₁` times that of the fixed block `A₂₂`; here `fromCols G₁ G₂` is `F * P` reindexed
along `e`. -/
theorem charpoly_add_mul_eq_of_reindex_eq_fromBlocks [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (hA : reindex e.symm e.symm ((↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R)) =
      fromBlocks A₁₁ A₁₂ 0 A₂₂)
    (hB : reindex e.symm (Equiv.refl m) ((↑P⁻¹ : Matrix n n R) * B) = fromRows B₁ 0)
    {F : Matrix m n R} {G₁ : Matrix m ι₁ R} {G₂ : Matrix m ι₂ R}
    (hF : reindex (Equiv.refl m) e.symm (F * (P : Matrix n n R)) = fromCols G₁ G₂) :
    (A + B * F).charpoly = (A₁₁ + B₁ * G₁).charpoly * A₂₂.charpoly := by
  rw [← charpoly_fromBlocks_zero₂₁ _ (A₁₂ + B₁ * G₂), ← reindex_units_conj_add_mul_eq_fromBlocks
    hA hB hF, charpoly_reindex, coe_units_inv, charpoly_units_conj']

end CommRing

end ClosedLoop

/-- **The uncontrollable modes are fixed by feedback.** There is a monic polynomial `p`, of degree
`Fintype.card n` minus the dimension of the reachable subspace, that divides the characteristic
polynomial of `A + B * F` for every state feedback `F`: the characteristic polynomial of the
lower diagonal block of the Kalman decomposition
(`Matrix.charpoly_add_mul_eq_of_reindex_eq_fromBlocks`). -/
theorem exists_monic_dvd_charpoly_add_mul (A : Matrix n n K) (B : Matrix n m K) :
    ∃ p : K[X], p.Monic ∧ p.natDegree + finrank K (reachableSubspace A B) = Fintype.card n ∧
      ∀ F : Matrix m n K, p ∣ (A + B * F).charpoly := by
  obtain ⟨r, s, e, P, A₁₁, A₁₂, A₂₂, B₁, hr, hA, hB, -, -⟩ := exists_kalmanDecomposition A B
  refine ⟨A₂₂.charpoly, charpoly_monic _, ?_, fun F => ?_⟩
  · rw [charpoly_natDegree_eq_dim, ← hr, ← Fintype.card_congr e, Fintype.card_sum]
    simp [add_comm]
  rw [charpoly_add_mul_eq_of_reindex_eq_fromBlocks hA hB (fromCols_toCols _).symm]
  exact dvd_mul_left _ _

end Matrix
