/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.Cluster.BFZ.ExchangeMatrix
import TauCeti.Algebra.Cluster.BFZ.Occurrences

/-!
# Full column rank of the BFZ exchange matrix

Take the row at the predecessor of each exchangeable column. Ordering these rows by the
corresponding columns makes the resulting minor lower triangular. Its diagonal entries are
the signs of the column letters, so its determinant is a unit. The matrix has full column
rank after scalar change to any nontrivial commutative ring.

## References

* A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double
  Bruhat cells*, Duke Mathematical Journal 126 (2005), Proposition 2.6.
-/

public section

namespace List

variable {r : ℕ}

private noncomputable def bfzPredecessorRow (w : List (Fin r × Bool))
    (l : {l : Fin (r + w.length) // IsBfzExchangeable w l}) : Fin (r + w.length) :=
  (exists_bfzSuccessor_eq_of_le w ((isBfzExchangeable_iff w l).mp l.property).1).choose

private theorem bfzSuccessor_bfzPredecessorRow (w : List (Fin r × Bool))
    (l : {l : Fin (r + w.length) // IsBfzExchangeable w l}) :
    bfzSuccessor w (bfzPredecessorRow w l) = l.val :=
  (exists_bfzSuccessor_eq_of_le w ((isBfzExchangeable_iff w l).mp l.property).1).choose_spec

/-- Select the predecessor row of every exchangeable column. Distinct columns have distinct
predecessor rows because each row has a single successor. -/
noncomputable def bfzPredecessorRows (w : List (Fin r × Bool)) :
    {l : Fin (r + w.length) // IsBfzExchangeable w l} ↪ Fin (r + w.length) where
  toFun := bfzPredecessorRow w
  inj' := by
    intro l l' h
    apply Subtype.ext
    apply WithTop.coe_injective
    simpa only [bfzSuccessor_bfzPredecessorRow] using congrArg (bfzSuccessor w) h

/-- The selected row has the corresponding column position as its successor. -/
@[simp]
theorem bfzSuccessor_bfzPredecessorRows (w : List (Fin r × Bool))
    (l : {l : Fin (r + w.length) // IsBfzExchangeable w l}) :
    bfzSuccessor w (bfzPredecessorRows w l) = l.val :=
  bfzSuccessor_bfzPredecessorRow w l

/-- The row selected for a column is the unique position whose successor is that column. -/
@[simp]
theorem bfzPredecessorRows_eq_iff (w : List (Fin r × Bool))
    (l : {l : Fin (r + w.length) // IsBfzExchangeable w l}) (k : Fin (r + w.length)) :
    bfzPredecessorRows w l = k ↔ bfzSuccessor w k = l.val := by
  constructor
  · intro h
    simpa only [h] using bfzSuccessor_bfzPredecessorRows w l
  · exact eq_of_bfzSuccessor_eq_coe w (bfzSuccessor_bfzPredecessorRows w l)

/-- The square minor obtained from all the predecessor rows, indexed by the exchangeable
columns in both coordinates. -/
noncomputable def bfzPredecessorMinor (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ) :
    Matrix {l : Fin (r + w.length) // IsBfzExchangeable w l}
      {l : Fin (r + w.length) // IsBfzExchangeable w l} ℤ :=
  (bfzExchangeMatrix w A).submatrix (bfzPredecessorRows w) id

/-- A predecessor minor entry is the exchange matrix entry at the selected predecessor row. -/
@[simp]
theorem bfzPredecessorMinor_apply (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    (i j : {l : Fin (r + w.length) // IsBfzExchangeable w l}) :
    bfzPredecessorMinor w A i j = bfzExchangeMatrix w A (bfzPredecessorRows w i) j := by
  simp [bfzPredecessorMinor]

/-- Entries above the diagonal vanish because the row's successor precedes the column. -/
theorem isLowerTriangular_bfzPredecessorMinor (w : List (Fin r × Bool))
    (A : Matrix (Fin r) (Fin r) ℤ) : (bfzPredecessorMinor w A).IsLowerTriangular := by
  intro i j hij
  rw [bfzPredecessorMinor_apply]
  apply bfzExchangeMatrix_apply_of_bfzSuccessor_lt
  rw [bfzSuccessor_bfzPredecessorRows, WithTop.coe_lt_coe]
  exact hij

/-- The predecessor minor has a unit determinant. -/
theorem isUnit_det_bfzPredecessorMinor (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ) :
    IsUnit (bfzPredecessorMinor w A).det := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_bfzPredecessorMinor w A)]
  refine IsUnit.prod_univ_iff.mpr fun i ↦ ?_
  rw [bfzPredecessorMinor_apply,
    bfzExchangeMatrix_apply_of_bfzSuccessor_eq _ _ _ _ (bfzSuccessor_bfzPredecessorRows w i)]
  split <;> simp

/-- The BFZ exchange matrix has full column rank after mapping the entries into a nontrivial
commutative ring of any characteristic. -/
theorem rank_map_bfzExchangeMatrix (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    {R : Type*} [CommRing R] [Nontrivial R] :
    ((bfzExchangeMatrix w A).map (Int.castRingHom R)).rank =
      Fintype.card {l : Fin (r + w.length) // IsBfzExchangeable w l} := by
  let B := (bfzExchangeMatrix w A).map (Int.castRingHom R)
  have hMinor : IsUnit (B.submatrix (bfzPredecessorRows w) id).det := by
    rw [← RingHom.map_det_submatrix]
    exact (isUnit_det_bfzPredecessorMinor w A).map (Int.castRingHom R)
  refine le_antisymm (Matrix.rank_le_card_width B) ?_
  rw [← Matrix.rank_of_det_mem_nonZeroDivisors hMinor.mem_nonZeroDivisors]
  exact Matrix.rank_submatrix_le B (bfzPredecessorRows w) id

end List
