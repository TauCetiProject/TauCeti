/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Rank.Block
public import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic
import TauCeti.Data.Matrix.Block

/-!
# Rank of generalized Schur complements

Let `M = [[A, B], [C, D]]` be a block matrix with `A U = B` and `L A = C`, for instance
`U = G B` and `L = C G` for a generalized inverse `G` of `A` (`A G A = A`) when the columns of
`B` lie in the column space of `A` and the rows of `C` in the row space of `A`. Over a
commutative domain, Guttman's rank formula `rank M = rank A + rank (D - C U)` holds. The row
index `m` of `A` and the column indices `p` and `q` are finite; the row index `n` of `C` and `D`
need not be finite.

## Main statements

* `Matrix.rank_fromBlocks_eq_add_rank_sub_of_mul_eq`: Guttman's rank formula with the block
  equations `A U = B` and `L A = C`.
* `Matrix.rank_fromBlocks_eq_add_rank_sub`: Guttman's rank formula with `A G B = B` and
  `C G A = C`.
* `Matrix.rank_map_eq_rank_map_schurCompl_add`: the rank of the image of a matrix with invertible
  leading block under a ring homomorphism, through its Schur complement `Matrix.schurCompl`.

## References

* G. P. H. Styan, *Schur complements and linear statistical models*, Proceedings of the First
  International Tampere Seminar on Linear Statistical Models and their Applications (1983),
  University of Tampere (1985), 37–75: (1.4)–(1.5) and (1.43)–(1.46).
-/

public section

namespace Matrix

variable {m n p q R : Type*} [CommRing R] [IsDomain R] [Fintype m] [Fintype p] [Finite q]

/-- **Guttman's rank formula for generalized Schur complements**, with the block equations.
Over a commutative domain, if `A U = B` and `L A = C`, then the rank of `[[A, B], [C, D]]` is
`rank A + rank (D - C U)`. The indices `m`, `p` and `q` are finite; `n` need not be finite. -/
theorem rank_fromBlocks_eq_add_rank_sub_of_mul_eq (A : Matrix m p R) {B : Matrix m q R}
    {C : Matrix n p R} {D : Matrix n q R} {L : Matrix n m R} {U : Matrix p q R}
    (hU : A * U = B) (hL : L * A = C) :
    (fromBlocks A B C D).rank = A.rank + (D - C * U).rank := by
  classical
  have := Fintype.ofFinite q
  rw [fromBlocks_eq_fromBlocks_zero₁₂_mul A C D hU,
    rank_mul_eq_left_of_isUnit_det _ _ (by simp),
    rank_fromBlocks_zero₁₂_of_mul_eq A _ hL]

/-- **Guttman's rank formula for generalized Schur complements.** Over a commutative domain, if
`A G B = B` and `C G A = C`, then the rank of `[[A, B], [C, D]]` is `rank A + rank (D - C G B)`.
The indices `m`, `p` and `q` are finite; `n` need not be finite. For a square invertible `A` over
a field and `G = A⁻¹` this is Guttman's formula for the Schur complement `D - C A⁻¹ B`. -/
theorem rank_fromBlocks_eq_add_rank_sub (A : Matrix m p R) {B : Matrix m q R}
    {C : Matrix n p R} {D : Matrix n q R} {G : Matrix p m R} (hB : A * G * B = B)
    (hC : C * G * A = C) :
    (fromBlocks A B C D).rank = A.rank + (D - C * G * B).rank := by
  rw [Matrix.mul_assoc C G B]
  exact rank_fromBlocks_eq_add_rank_sub_of_mul_eq A (by rw [← Matrix.mul_assoc, hB]) hC

/-- Let `M` be a square block matrix over a commutative ring `S` whose leading block `M₁₁` of size
`m` is invertible. Then along any ring homomorphism `f` from `S` to a commutative domain, the rank
of the image of `M` is the rank of the image of its Schur complement plus `m`. -/
theorem rank_map_eq_rank_map_schurCompl_add {S : Type*} [CommRing S] [Finite n] [DecidableEq m]
    (M : Matrix (m ⊕ n) (m ⊕ n) S) (hM : IsUnit M.toBlocks₁₁.det) (f : S →+* R) :
    (M.map f).rank = ((schurCompl M).map f).rank + Fintype.card m := by
  have h1 : M.toBlocks₁₁.map f * M.toBlocks₁₁⁻¹.map f = 1 := by
    simp [← Matrix.map_mul, mul_nonsing_inv _ hM]
  have h2 : M.toBlocks₁₁⁻¹.map f * M.toBlocks₁₁.map f = 1 := by
    simp [← Matrix.map_mul, nonsing_inv_mul _ hM]
  have h := rank_fromBlocks_eq_add_rank_sub (M.toBlocks₁₁.map f) (B := M.toBlocks₁₂.map f)
    (C := M.toBlocks₂₁.map f) (D := M.toBlocks₂₂.map f) (G := M.toBlocks₁₁⁻¹.map f)
    (by simp [h1]) (by simp [Matrix.mul_assoc, h2])
  rw [← fromBlocks_map, fromBlocks_toBlocks, rank_of_isUnit _ (.of_mul_eq_one _ h1)] at h
  simpa [schurCompl_def, Matrix.map_sub, Matrix.map_mul, add_comm] using h

end Matrix
