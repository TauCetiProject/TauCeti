/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Reachable
public import TauCeti.LinearAlgebra.Matrix.Hankel
import TauCeti.Algebra.LinearRecurrence.Basic

/-!
# Block Hankel matrices of Markov sequences

A discrete-time linear system `x (k + 1) = A x k + B u k`, `y k = C x k` responds to a unit input
pulse with its *Markov parameters* `C * A ^ k * B`, a sequence of `p × m` matrices. Realization
theory reads the state dimension of such systems off the *block Hankel matrices* of a sequence
`M : ℕ → Matrix p m R`: the matrix with `s` block rows and `t` block columns whose block `(i, j)` is
`M (i + j)`.

The basic fact is the factorization of the block Hankel matrices of a Markov sequence: with
`R_t = [B, A B, …, A ^ (t - 1) B]`, the *extended controllability matrix* of `(A, B)` with `t`
block columns, and `O_s = R_s(Aᵀ, Cᵀ)ᵀ`, which stacks `C, C A, …, C A ^ (s - 1)`, the block Hankel
matrix of `k ↦ C * A ^ k * B` is `O_s * R_t`, and that of the shifted sequence
`k ↦ C * A ^ (k + 1) * B` is `O_s * A * R_t`. Hence no block Hankel matrix of a Markov sequence
has rank larger than the dimension of the state space.

Conversely, if the ranks of the square block Hankel matrices of a sequence over a field are
bounded, then all its entries solve one common linear recurrence: the entries of the sequence
satisfy a linear recursion with shared scalar coefficients. This is one step in the
characterization of the sequences that have a realization.

## Main definitions

* `TauCeti.blockHankelMatrix M s t`: the block Hankel matrix with `s` block rows and `t` block
  columns of a sequence `M` of matrices.
* `Matrix.extendedCtrbMatrix A B t`: the extended controllability matrix
  `[B, A B, …, A ^ (t - 1) B]`.

## Main results

* `Matrix.extendedCtrbMatrix_card`: with `Fintype.card n` block columns the extended
  controllability matrix is `Matrix.ctrbMatrix`.
* `Matrix.transpose_extendedCtrbMatrix_mul_pow_mul_extendedCtrbMatrix`: the factorization
  `O_s * A ^ j * R_t` of the block Hankel matrix of `k ↦ C * A ^ (k + j) * B`, with the special
  cases `Matrix.transpose_extendedCtrbMatrix_mul_extendedCtrbMatrix` (`j = 0`) and
  `Matrix.transpose_extendedCtrbMatrix_mul_mul_extendedCtrbMatrix` (`j = 1`).
* `TauCeti.rank_blockHankelMatrix_le_card`: the block Hankel matrices of a Markov sequence have
  rank at most the dimension of the state space.
* `TauCeti.exists_linearRecurrence_of_bddAbove_rank_blockHankelMatrix`: if the square block
  Hankel matrices of a sequence over a field have bounded rank, then all entries of the sequence
  solve one linear recurrence.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Texts in Applied Mathematics 6, Springer, 1998: Lemma 6.5.5, Corollary 6.5.6
  and equation (6.20) (p. 285), and Proposition 6.6.1 (p. 290).
-/

public section

open Matrix Polynomial

namespace TauCeti

variable {R : Type*} {m p : Type*}

/-- The block Hankel matrix of a sequence `M : ℕ → Matrix p m R` with `s` block rows and `t`
block columns: its block `(i, j)` is `M (i + j)`, so its entry at `((i, a), (j, b))` is
`M (i + j) a b`. -/
def blockHankelMatrix (M : ℕ → Matrix p m R) (s t : ℕ) : Matrix (Fin s × p) (Fin t × m) R :=
  of fun x y => M (x.1 + y.1) x.2 y.2

@[simp]
theorem blockHankelMatrix_apply (M : ℕ → Matrix p m R) (s t : ℕ) (i : Fin s) (a : p) (j : Fin t)
    (b : m) : blockHankelMatrix M s t (i, a) (j, b) = M (i + j) a b :=
  (rfl)

/-- The transpose of a block Hankel matrix is the block Hankel matrix of the transposed
sequence. -/
theorem transpose_blockHankelMatrix (M : ℕ → Matrix p m R) (s t : ℕ) :
    (blockHankelMatrix M s t)ᵀ = blockHankelMatrix (fun k => (M k)ᵀ) t s := by
  ext ⟨j, b⟩ ⟨i, a⟩
  simp [add_comm]

/-- The entry `(a, b)` of the blocks of a square block Hankel matrix forms the Hankel matrix of
the entry sequence `k ↦ M k a b`. -/
theorem submatrix_blockHankelMatrix (M : ℕ → Matrix p m R) (N : ℕ) (a : p) (b : m) :
    (blockHankelMatrix M N N).submatrix (·, a) (·, b) = hankelMatrix (fun k => M k a b) N := by
  ext i j
  simp [hankelMatrix_apply]

end TauCeti

namespace Matrix

variable {R : Type*} {m n p : Type*} [Fintype n] [DecidableEq n]

section Semiring

variable [Semiring R]

/-- The extended controllability matrix `[B, A B, …, A ^ (t - 1) B]` of `(A, B)` with `t` block
columns: its column `(k, j)` is column `j` of `A ^ k * B`. With `t = Fintype.card n` it is
`Matrix.ctrbMatrix A B` (`Matrix.extendedCtrbMatrix_card`). The transpose of
`extendedCtrbMatrix Aᵀ Cᵀ s` stacks `C, C A, …, C A ^ (s - 1)`. -/
def extendedCtrbMatrix (A : Matrix n n R) (B : Matrix n m R) (t : ℕ) : Matrix n (Fin t × m) R :=
  of fun i kj => (A ^ (kj.1 : ℕ) * B) i kj.2

@[simp]
theorem extendedCtrbMatrix_apply (A : Matrix n n R) (B : Matrix n m R) (t : ℕ) (i : n)
    (k : Fin t) (j : m) : extendedCtrbMatrix A B t i (k, j) = (A ^ (k : ℕ) * B) i j :=
  (rfl)

end Semiring

section CommSemiring

variable [CommSemiring R]

/-- With `Fintype.card n` block columns, the extended controllability matrix is the
controllability matrix. -/
theorem extendedCtrbMatrix_card (A : Matrix n n R) (B : Matrix n m R) :
    extendedCtrbMatrix A B (Fintype.card n) = ctrbMatrix A B := by
  ext i ⟨k, j⟩
  simp

/-- The entry `(k, i), j` of the transpose of the extended controllability matrix of `(Aᵀ, Cᵀ)`
is the corresponding entry of `C * A ^ k`. It is a pre-simp lemma, so that `simp` uses it before
`transpose_apply` unfolds the transpose. -/
@[simp↓]
theorem transpose_extendedCtrbMatrix_apply (A : Matrix n n R) (C : Matrix p n R) (s : ℕ)
    (k : Fin s) (i : p) (j : n) :
    (extendedCtrbMatrix Aᵀ Cᵀ s)ᵀ (k, i) j = (C * A ^ (k : ℕ)) i j := by
  simp [← transpose_pow, ← transpose_mul]

/-- **Factorization of block Hankel matrices.** The block Hankel matrix of the Markov sequence
`k ↦ C * A ^ (k + j) * B` is `O_s * A ^ j * R_t`, where `R_t = extendedCtrbMatrix A B t` and
`O_s = (extendedCtrbMatrix Aᵀ Cᵀ s)ᵀ` stacks `C, C A, …, C A ^ (s - 1)`. -/
theorem transpose_extendedCtrbMatrix_mul_pow_mul_extendedCtrbMatrix (A : Matrix n n R)
    (B : Matrix n m R) (C : Matrix p n R) (s t j : ℕ) :
    (extendedCtrbMatrix Aᵀ Cᵀ s)ᵀ * A ^ j * extendedCtrbMatrix A B t =
      TauCeti.blockHankelMatrix (fun k => C * A ^ (k + j) * B) s t := by
  ext ⟨k, a⟩ ⟨l, b⟩
  have hentry : ((extendedCtrbMatrix Aᵀ Cᵀ s)ᵀ * A ^ j * extendedCtrbMatrix A B t) (k, a) (l, b) =
      (C * A ^ (k : ℕ) * A ^ j * (A ^ (l : ℕ) * B)) a b := by
    simp only [Matrix.mul_apply, transpose_extendedCtrbMatrix_apply, extendedCtrbMatrix_apply]
  rw [hentry, TauCeti.blockHankelMatrix_apply, add_right_comm, pow_add, pow_add]
  simp only [Matrix.mul_assoc]

/-- The block Hankel matrix of the Markov sequence `k ↦ C * A ^ k * B` is `O_s * R_t`. -/
theorem transpose_extendedCtrbMatrix_mul_extendedCtrbMatrix (A : Matrix n n R)
    (B : Matrix n m R) (C : Matrix p n R) (s t : ℕ) :
    (extendedCtrbMatrix Aᵀ Cᵀ s)ᵀ * extendedCtrbMatrix A B t =
      TauCeti.blockHankelMatrix (fun k => C * A ^ k * B) s t := by
  simpa using transpose_extendedCtrbMatrix_mul_pow_mul_extendedCtrbMatrix A B C s t 0

/-- Shifting a Markov sequence inserts the state matrix into the factorization: the block Hankel
matrix of `k ↦ C * A ^ (k + 1) * B` is `O_s * A * R_t`. -/
theorem transpose_extendedCtrbMatrix_mul_mul_extendedCtrbMatrix (A : Matrix n n R)
    (B : Matrix n m R) (C : Matrix p n R) (s t : ℕ) :
    (extendedCtrbMatrix Aᵀ Cᵀ s)ᵀ * A * extendedCtrbMatrix A B t =
      TauCeti.blockHankelMatrix (fun k => C * A ^ (k + 1) * B) s t := by
  simpa using transpose_extendedCtrbMatrix_mul_pow_mul_extendedCtrbMatrix A B C s t 1

end CommSemiring

end Matrix

namespace TauCeti

variable {R K : Type*} {m n p : Type*}

/-- The block Hankel matrices of the Markov sequence `k ↦ C * A ^ k * B` have rank at most the
dimension of the state space. -/
theorem rank_blockHankelMatrix_le_card [Fintype n] [DecidableEq n] [Finite m] [CommSemiring R]
    [StrongRankCondition R] (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R) (s t : ℕ) :
    (blockHankelMatrix (fun k => C * A ^ k * B) s t).rank ≤ Fintype.card n := by
  rw [← transpose_extendedCtrbMatrix_mul_extendedCtrbMatrix]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

/-- **Bounded block Hankel rank gives a common recurrence.** If the ranks of the square block
Hankel matrices of a sequence `M` of matrices over a field are bounded, then all the entry
sequences `k ↦ M k a b` solve one linear recurrence. -/
theorem exists_linearRecurrence_of_bddAbove_rank_blockHankelMatrix [Field K] [Finite m]
    [Finite p] {M : ℕ → Matrix p m K}
    (h : BddAbove (Set.range fun N => (blockHankelMatrix M N N).rank)) :
    ∃ E : LinearRecurrence K, ∀ a b, E.IsSolution fun k => M k a b := by
  have := Fintype.ofFinite (p × m)
  obtain ⟨ρ, hρ⟩ := h
  -- each entry sequence solves a recurrence, as its Hankel matrices are sections
  have hent (a : p) (b : m) : ∃ E : LinearRecurrence K, E.IsSolution fun k => M k a b := by
    obtain ⟨E, -, hE⟩ := exists_linearRecurrence_of_rank_hankelMatrix_le (ρ := ρ) fun N => by
      rw [← submatrix_blockHankelMatrix]
      exact (rank_submatrix_le_of_finite_width _ _ _).trans (hρ ⟨N, rfl⟩)
    exact ⟨E, hE⟩
  choose E hE using hent
  -- the product of the characteristic polynomials is the characteristic polynomial of a
  -- recurrence solved by every entry sequence
  obtain ⟨F, -, hF⟩ := LinearRecurrence.exists_charPoly_eq_of_monic
    (monic_prod_of_monic Finset.univ (fun x : p × m => (E x.1 x.2).charPoly)
      fun x _ => (E x.1 x.2).charPoly_monic)
  refine ⟨F, fun a b => isSolution_iff_rieszFunctional_charPoly_mul_eq_zero.mpr fun r => ?_⟩
  obtain ⟨g, hg⟩ : (E a b).charPoly ∣ F.charPoly :=
    hF ▸ Finset.dvd_prod_of_mem (fun x : p × m => (E x.1 x.2).charPoly) (Finset.mem_univ (a, b))
  rw [hg, mul_assoc]
  exact isSolution_iff_rieszFunctional_charPoly_mul_eq_zero.mp (hE a b) _

end TauCeti
