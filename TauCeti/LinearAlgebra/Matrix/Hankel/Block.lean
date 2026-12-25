/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hankel
import TauCeti.Algebra.LinearRecurrence.Basic

/-!
# Block Hankel matrices

The *block Hankel matrix* with `s` block rows and `t` block columns of a sequence
`M : ℕ → Matrix p m R` of matrices is the matrix whose block `(i, j)` is `M (i + j)`. Realization
theory reads the state dimension of a linear system off the block Hankel matrices of its sequence
of Markov parameters; the factorization of these matrices for Markov sequences is in
`TauCeti.LinearAlgebra.Matrix.Control.BlockHankel`.

If the ranks of the square block Hankel matrices of a sequence over a field are bounded, then all
its entries solve one common linear recurrence: the entries of the sequence satisfy a linear
recursion with shared scalar coefficients. This is one step in the characterization of the
sequences that have a realization.

## Main definitions

* `TauCeti.blockHankelMatrix M s t`: the block Hankel matrix with `s` block rows and `t` block
  columns of a sequence `M` of matrices.

## Main results

* `TauCeti.submatrix_blockHankelMatrix`: the entries `(a, b)` of the blocks of a square block
  Hankel matrix form the Hankel matrix of the entry sequence `k ↦ M k a b`.
* `TauCeti.exists_linearRecurrence_of_bddAbove_rank_blockHankelMatrix`: if the square block
  Hankel matrices of a sequence over a field have bounded rank, then all entries of the sequence
  solve one linear recurrence.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Texts in Applied Mathematics 6, Springer, 1998: Proposition 6.6.1 (p. 290).
-/

public section

open Matrix Polynomial

namespace TauCeti

variable {R K : Type*} {m p : Type*}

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
@[simp]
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
