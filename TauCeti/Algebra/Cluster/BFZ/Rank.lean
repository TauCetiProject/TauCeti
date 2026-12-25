/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.Cluster.BFZ.ExchangeMatrix

/-!
# Full column rank of the BFZ exchange matrix

Take the predecessor at the same colour for each exchangeable column. Ordering these rows
by the prefix lengths of their corresponding columns makes the resulting minor lower
triangular. Its diagonal entries are the signs of the column letters, so its determinant
is a unit. The matrix has full column rank after scalar change to any nontrivial
commutative ring.

## References

* A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double
  Bruhat cells*, Duke Mathematical Journal 126 (2005), Proposition 2.6.
-/

public section

namespace List

variable {I : Type*} [DecidableEq I]

/-- Select the predecessor row of every exchangeable column. Distinct columns have distinct
predecessors because each row has a single successor. -/
def bfzPredecessorRows (w : List (I ⊕ I)) : w.BfzExchangeable ↪ w.BfzVertex where
  toFun := fun v ↦ v.val.predecessor
  inj' := by
    intro u v h
    apply Subtype.ext
    apply Option.some.inj
    rw [← BfzVertex.successor_predecessor u.val u.property.level_pos,
      ← BfzVertex.successor_predecessor v.val v.property.level_pos]
    exact congrArg BfzVertex.successor h

/-- The selected row has the corresponding column vertex as its successor. -/
@[simp]
theorem successor_bfzPredecessorRows (w : List (I ⊕ I)) (v : w.BfzExchangeable) :
    (w.bfzPredecessorRows v).successor = some v.val :=
  BfzVertex.successor_predecessor _ v.property.level_pos

/-- The selected predecessor row is the unique vertex with the corresponding successor. -/
@[simp]
theorem bfzPredecessorRows_eq_iff (w : List (I ⊕ I)) (v : w.BfzExchangeable) (u : w.BfzVertex) :
    w.bfzPredecessorRows v = u ↔ u.successor = some v.val :=
  BfzVertex.predecessor_eq_iff v.property.level_pos

/-- The square minor obtained from all the predecessor rows, indexed by the exchangeable
vertices in both coordinates. -/
def bfzPredecessorMinor (w : List (I ⊕ I)) (A : Matrix I I ℤ) :
    Matrix w.BfzExchangeable w.BfzExchangeable ℤ :=
  (w.bfzExchangeMatrix A).submatrix (w.bfzPredecessorRows) id

@[simp]
theorem bfzPredecessorMinor_apply (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (u v : w.BfzExchangeable) :
    w.bfzPredecessorMinor A u v = w.bfzExchangeMatrix A (w.bfzPredecessorRows u) v := by
  rfl

/-- The predecessor minor is lower triangular in the prefix order on the columns. -/
theorem bfzPredecessorMinor_apply_eq_zero_of_lt (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (u v : w.BfzExchangeable) (h : u.val.wordPrefix.length < v.val.wordPrefix.length) :
    w.bfzPredecessorMinor A u v = 0 := by
  rw [bfzPredecessorMinor_apply]
  apply bfzExchangeMatrix_apply_eq_zero_of_successorPrefixLength_lt
  rw [BfzVertex.successorPrefixLength_of_successor_eq_some (successor_bfzPredecessorRows w u),
    WithTop.coe_lt_coe]
  exact h

/-- The predecessor minor has a unit determinant. -/
theorem isUnit_det_bfzPredecessorMinor (w : List (I ⊕ I)) (A : Matrix I I ℤ) :
    IsUnit (w.bfzPredecessorMinor A).det := by
  let : LinearOrder w.BfzExchangeable :=
    LinearOrder.lift' (fun v ↦ v.val.wordPrefix.length)
      (bfzExchangeable_wordPrefix_length_injective w)
  have hTriangular : (w.bfzPredecessorMinor A).IsLowerTriangular :=
    fun u v h ↦ bfzPredecessorMinor_apply_eq_zero_of_lt w A u v h
  rw [Matrix.det_of_isLowerTriangular _ hTriangular]
  refine IsUnit.prod_univ_iff.mpr fun v ↦ ?_
  rw [bfzPredecessorMinor_apply,
    bfzExchangeMatrix_apply_of_successor_eq_some _ _ _ _ (successor_bfzPredecessorRows w v)]
  exact v.val.isUnit_sign

/-- The BFZ exchange matrix has full column rank after mapping the entries into a nontrivial
commutative ring of any characteristic. -/
theorem rank_map_bfzExchangeMatrix (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    {R : Type*} [CommRing R] [Nontrivial R] :
    ((w.bfzExchangeMatrix A).map (Int.castRingHom R)).rank = Fintype.card w.BfzExchangeable := by
  let B := (w.bfzExchangeMatrix A).map (Int.castRingHom R)
  have hMinor : IsUnit (B.submatrix (w.bfzPredecessorRows) id).det := by
    rw [← RingHom.map_det_submatrix]
    exact (isUnit_det_bfzPredecessorMinor w A).map (Int.castRingHom R)
  refine le_antisymm (Matrix.rank_le_card_width B) ?_
  rw [← Matrix.rank_of_det_mem_nonZeroDivisors hMinor.mem_nonZeroDivisors]
  exact Matrix.rank_submatrix_le_of_finite_width B (w.bfzPredecessorRows) id

end List
