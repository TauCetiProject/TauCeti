/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.BlockHankel
public import TauCeti.LinearAlgebra.Matrix.Rank.Factorization
import TauCeti.LinearAlgebra.Matrix.Intertwining
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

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

variable {K : Type*} [Field K]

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
  obtain ⟨hu, ha⟩ := existsUnique_mul_mul_of_rank_factorization O R
    (F := Eᵀ) (D := D)
    (H' := blockHankelMatrix (fun k => C₀ * A₀ ^ (k + 1) * B₀) s t)
    (by rw [← h, ← Matrix.mul_assoc, hF, h']) (by
      rw [← h, Matrix.mul_assoc, hD, ← Matrix.mul_assoc, h']) hr hOR
  refine ⟨hu, fun A hA j => ?_⟩
  calc
    O * A ^ j * R = Eᵀ ^ j * blockHankelMatrix (fun k => C₀ * A₀ ^ k * B₀) s t := by
      rw [← pow_mul_eq_mul_pow_of_mul_eq_mul (ha A hA) j, Matrix.mul_assoc, hOR]
    _ = (extendedCtrbMatrix A₀ᵀ C₀ᵀ s)ᵀ * A₀ ^ j * extendedCtrbMatrix A₀ B₀ t := by
      rw [← h, ← Matrix.mul_assoc, pow_mul_eq_mul_pow_of_mul_eq_mul hF]
    _ = _ := transpose_extendedCtrbMatrix_mul_pow_mul_extendedCtrbMatrix A₀ B₀ C₀ s t j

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
        let B := R.submatrix id (fun j => (⟨0, ht₀⟩, j))
        let C := O.submatrix (fun i => (⟨0, hs₀⟩, i)) id
        (∀ k : ℕ, C * A ^ k * B = M k) ∧ IsControllable A B ∧ IsObservable A C := by
  obtain ⟨hu, hp⟩ := existsUnique_mul_mul_eq_blockHankelMatrix_succ h₀ hs ht hr O R hOR
  refine ⟨hu, fun A hA => ?_⟩
  let f : p → Fin s × p := fun i => (⟨0, hs₀⟩, i)
  let g : m → Fin t × m := fun j => (⟨0, ht₀⟩, j)
  let B := R.submatrix id g
  let C := O.submatrix f id
  have he (k : ℕ) : C * A ^ k * B = M k := by
    dsimp only [C, B]
    rw [submatrix_mul_mul_submatrix O (A ^ k) R f g, hp A hA k]
    ext i j
    simp only [submatrix_apply, f, g, blockHankelMatrix_apply, Nat.zero_add]
  exact ⟨he, isControllable_and_isObservable_of_rank_blockHankelMatrix
    (A := A) (B := B) (C := C) (s := s) (t := t) (by simpa only [he] using hr)⟩

end Matrix
