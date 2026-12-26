/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.BlockHankel
public import TauCeti.LinearAlgebra.Matrix.Control.Observability
import TauCeti.LinearAlgebra.Matrix.Intertwining
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Ho–Kalman realization from a rank factorization

Let `H` be a rectangular block Hankel matrix of a Markov sequence and `H⁺` the matrix
obtained by shifting that sequence one step. Once both block horizons reach the dimension
of a realization, shifting acts on either side of `H`: there are matrices with
`F * H = H⁺ = H * D`.

Given any rank factorization `H = O * R`, the equation `O * A * R = H⁺` determines a unique
state matrix. The relation `F * O = O * A` then recovers *every* shift, not just the samples
used to form the two matrices. The first block column of `R` and first block row of `O`
complete a controllable and observable realization.

## References

* B. L. Ho and R. E. Kalman, *Effective construction of linear state-variable models from
  input/output functions*, Regelungstechnik 14 (1966), 545–548.
-/

public section

open TauCeti

namespace Matrix

variable {m n p r : Type*} [Fintype m] [Fintype p] [Fintype n] [DecidableEq n]
  [Fintype r] [DecidableEq r] {s t : ℕ}

/-- Once the columns span the reachable subspace, a time shift can be performed by
right multiplication on the extended controllability matrix. -/
theorem exists_extendedCtrbMatrix_mul_eq_mul {S : Type*} [CommRing S]
    (A : Matrix n n S) (B : Matrix n m S) (ht : Fintype.card n ≤ t) :
    ∃ D, extendedCtrbMatrix A B t * D = A * extendedCtrbMatrix A B t := by
  apply exists_mul_eq_of_range_le
  intro j
  rw [range_mulVecLin_extendedCtrbMatrix A B ht, col_mul_eq_mulVec_col]
  exact mulVec_mem_reachableSubspace_of_mem
    (range_mulVecLin_extendedCtrbMatrix_le_reachableSubspace t (col_mem_range_mulVecLin _ j))

variable {K : Type*} [Field K]

omit [DecidableEq r] in
private theorem existsUnique_state_of_shift {H H' : Matrix p m K}
    {F : Matrix p p K} {D : Matrix m m K} (hF : F * H = H') (hD : H * D = H')
    {O : Matrix p r K} {R : Matrix r m K} (hr : H.rank = Fintype.card r) (hOR : O * R = H) :
    (∃! A : Matrix r r K, O * A * R = H') ∧
      ∀ A : Matrix r r K, O * A * R = H' → F * O = O * A := by
  classical
  have hO := (rank_eq_card_iff_mulVec_injective O).mp (rank_left_factor_eq hr hOR.symm)
  have hR : Rᵀ.rank = Fintype.card r := by
    rw [rank_transpose]
    exact le_antisymm R.rank_le_card_height
      (hr.symm.le.trans (hOR ▸ rank_mul_le_right O R))
  obtain ⟨L, hL⟩ := exists_mul_eq_one_of_linearIndependent_col (mulVec_injective_iff.mp hO)
  obtain ⟨S, hS⟩ := exists_mul_eq_one_of_linearIndependent_col
    (mulVec_injective_iff.mp ((rank_eq_card_iff_mulVec_injective _).mp hR))
  have hRS : R * Sᵀ = 1 := by simpa using congrArg Matrix.transpose hS
  have hshift (A : Matrix r r K) (hA : O * A * R = H') : F * O = O * A := by
    calc
      _ = F * (O * R) * Sᵀ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hRS, Matrix.mul_one]
      _ = _ := by rw [hOR, hF, ← hA, Matrix.mul_assoc, hRS, Matrix.mul_one]
  refine ⟨⟨L * (F * O), ?_, ?_⟩, hshift⟩
  · dsimp only
    rw [Matrix.mul_assoc O, Matrix.mul_assoc L, Matrix.mul_assoc F, hOR, hF, ← hD,
      ← hOR, Matrix.mul_assoc O, ← Matrix.mul_assoc L, hL, Matrix.one_mul]
  · intro A hA
    rw [hshift A hA, ← Matrix.mul_assoc, hL, Matrix.one_mul]

omit [Fintype m] [Fintype p] in
/-- **Ho's construction.** A rank factorization of a sufficiently large block Hankel matrix
determines a unique state matrix via the one-step shift. Its powers recover the block Hankel
matrices at all later shifts, even when the given realization is not minimal. -/
theorem existsUnique_mul_mul_eq_blockHankelMatrix_succ [Finite m] [Finite p]
    {M : ℕ → Matrix p m K}
    {A₀ : Matrix n n K} {B₀ : Matrix n m K} {C₀ : Matrix p n K}
    (h₀ : ∀ k, C₀ * A₀ ^ k * B₀ = M k) (hs : Fintype.card n ≤ s) (ht : Fintype.card n ≤ t)
    (hr : (blockHankelMatrix M s t).rank = Fintype.card r)
    (O : Matrix (Fin s × p) r K) (R : Matrix r (Fin t × m) K)
    (hOR : O * R = blockHankelMatrix M s t) :
    (∃! A : Matrix r r K, O * A * R = blockHankelMatrix (fun k => M (k + 1)) s t) ∧
      ∀ A : Matrix r r K, O * A * R = blockHankelMatrix (fun k => M (k + 1)) s t →
        ∀ j : ℕ, O * A ^ j * R = blockHankelMatrix (fun k => M (k + j)) s t := by
  classical
  let := Fintype.ofFinite m
  let := Fintype.ofFinite p
  obtain rfl : M = fun k => C₀ * A₀ ^ k * B₀ := (funext h₀).symm
  obtain ⟨D, hD⟩ := exists_extendedCtrbMatrix_mul_eq_mul A₀ B₀ ht
  obtain ⟨E, hE⟩ := exists_extendedCtrbMatrix_mul_eq_mul A₀ᵀ C₀ᵀ hs
  have hF : Eᵀ * (extendedCtrbMatrix A₀ᵀ C₀ᵀ s)ᵀ =
      (extendedCtrbMatrix A₀ᵀ C₀ᵀ s)ᵀ * A₀ := by
    simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose hE
  have h := transpose_extendedCtrbMatrix_mul_extendedCtrbMatrix A₀ B₀ C₀ s t
  have h' := transpose_extendedCtrbMatrix_mul_mul_extendedCtrbMatrix A₀ B₀ C₀ s t
  obtain ⟨hu, ha⟩ := existsUnique_state_of_shift (F := Eᵀ) (D := D)
    (H' := blockHankelMatrix (fun k => C₀ * A₀ ^ (k + 1) * B₀) s t)
    (by rw [← h, ← Matrix.mul_assoc, hF, h']) (by
      rw [← h, Matrix.mul_assoc, hD, ← Matrix.mul_assoc, h']) hr hOR
  refine ⟨hu, fun A hA j => ?_⟩
  rw [← pow_mul_eq_mul_pow_of_mul_eq_mul (ha A hA) j, Matrix.mul_assoc, hOR, ← h,
    ← Matrix.mul_assoc, pow_mul_eq_mul_pow_of_mul_eq_mul hF,
    transpose_extendedCtrbMatrix_mul_pow_mul_extendedCtrbMatrix]

/-- Full row rank of a controllability matrix at any horizon implies controllability. -/
theorem isControllable_of_rank_extendedCtrbMatrix {A : Matrix n n K} {B : Matrix n m K}
    (h : Fintype.card n ≤ (extendedCtrbMatrix A B t).rank) : IsControllable A B := by
  rw [isControllable_iff_rank_ctrbMatrix]
  refine le_antisymm (rank_le_card_height _) (h.trans ?_)
  rw [rank_ctrbMatrix, ← finrank_range_mulVecLin]
  exact Submodule.finrank_mono (range_mulVecLin_extendedCtrbMatrix_le_reachableSubspace
    (A := A) (B := B) t)

omit [Fintype p] in
/-- If even one block Hankel matrix has rank equal to the state dimension, then the
realization is controllable and observable. No lower bound on the block horizons is needed. -/
theorem isControllable_and_isObservable_of_rank_blockHankelMatrix [Finite p]
    {A : Matrix n n K} {B : Matrix n m K} {C : Matrix p n K}
    (h : (blockHankelMatrix (fun k => C * A ^ k * B) s t).rank = Fintype.card n) :
    IsControllable A B ∧ IsObservable A C := by
  let := Fintype.ofFinite p
  rw [← transpose_extendedCtrbMatrix_mul_extendedCtrbMatrix] at h
  refine ⟨isControllable_of_rank_extendedCtrbMatrix (t := t) ?_, ?_⟩
  · exact h.symm.le.trans (rank_mul_le_right _ _)
  rw [isObservable_iff_isControllable_transpose]
  apply isControllable_of_rank_extendedCtrbMatrix (t := s)
  rw [← rank_transpose (extendedCtrbMatrix Aᵀ Cᵀ s), ← h]
  exact rank_mul_le_left _ _

omit [Fintype p] in
/-- **Ho–Kalman realization.** The first block column and row of the rank factors supply
the input and output matrices. Together with the unique solution of the one-step shift
equation, they realize the entire sequence and give a controllable and observable system. -/
theorem hoKalman [Finite p] {M : ℕ → Matrix p m K}
    {A₀ : Matrix n n K} {B₀ : Matrix n m K} {C₀ : Matrix p n K}
    (h₀ : ∀ k, C₀ * A₀ ^ k * B₀ = M k) (hs : Fintype.card n ≤ s) (ht : Fintype.card n ≤ t)
    (hs₀ : 0 < s) (ht₀ : 0 < t) (hr : (blockHankelMatrix M s t).rank = Fintype.card r)
    (O : Matrix (Fin s × p) r K) (R : Matrix r (Fin t × m) K)
    (hOR : O * R = blockHankelMatrix M s t) :
    (∃! A : Matrix r r K, O * A * R = blockHankelMatrix (fun k => M (k + 1)) s t) ∧
      ∀ A : Matrix r r K, O * A * R = blockHankelMatrix (fun k => M (k + 1)) s t →
        let B := Matrix.of fun i j => R i (⟨0, ht₀⟩, j)
        let C := Matrix.of fun i j => O (⟨0, hs₀⟩, i) j
        (∀ k : ℕ, C * A ^ k * B = M k) ∧ IsControllable A B ∧ IsObservable A C := by
  obtain ⟨hu, hp⟩ := existsUnique_mul_mul_eq_blockHankelMatrix_succ h₀ hs ht hr O R hOR
  refine ⟨hu, fun A hA => ?_⟩
  intro B C
  have he (k : ℕ) : C * A ^ k * B = M k := by
    ext i j
    have h := congrArg (fun X => X (⟨0, hs₀⟩, i) (⟨0, ht₀⟩, j)) (hp A hA k)
    simpa only [blockHankelMatrix_apply, Nat.zero_add, Matrix.mul_apply, C, B, of_apply] using h
  exact ⟨he, isControllable_and_isObservable_of_rank_blockHankelMatrix
    (s := s) (t := t) (by simpa only [he] using hr)⟩

end Matrix
