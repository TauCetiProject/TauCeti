/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.CrossingChange.Basic
public import TauCeti.KnotTheory.Grid.Move.Stabilization
public import TauCeti.KnotTheory.Grid.Move.Transpose

import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Exchanging adjacent grid segments with a common endpoint

Adjacent columns that do not interleave can be exchanged by grid moves, and likewise for
rows. This extends the elementary commutation rule of `GridDiagram.movesTo_swapColumns`.
The distinction matters for symmetries of grid links. When two segments share an endpoint,
reversing the orientation of their marking arcs can destroy `GridDiagram.ColumnsNoninterleaving`,
even though the segments cannot alternate on the circle.

If there is just one common row, deleting that row and merging the adjacent columns gives
a smaller grid. The two orders of the columns are the two ways to split the merged column
at the deleted row. Both move back to the smaller grid by sliding the short row to a marking
and destabilizing. We use the stabilization slides of
`TauCeti.KnotTheory.Grid.Move.Stabilization` and the grid moves of Ozsváth--Stipsicz--Szabó,
*Grid Homology for Knots and Links*, Chapter 3.
-/

public section

namespace TauCeti.GridDiagram

variable {n : ℕ} (G : GridDiagram n)

/-- Inserting the short row with its `O` just right of its `X` gives a diagram equivalent to
the original one, at any height. -/
theorem movesTo_stabilizeX_succ (s : Fin n) (t : Fin (n + 1)) :
    (G.stabilizeX s.succ t s).MovesTo G := by
  let D (r : Fin (n + 1)) := G.stabilizeX s.succ r s
  -- At either marking the short row can be removed on both sides of the marking.
  have atO (r : Fin (n + 1)) (hr : r = (G.O s).castSucc ∨ r = (G.O s).succ) :
      (D r).MovesTo G := by
    dsimp only [D]
    rw [← stabilizeO_castSucc_eq_stabilizeX_succ]
    apply MovesTo.symm
    refine IsStabilization.movesTo ((isStabilization_iff _ _).mpr (.inl
      (G.isOStabilization_stabilizeO _ _ _ (.inl ?_) ?_)))
    · simp
    · rcases hr with rfl | rfl <;> simp
  have atX (r : Fin (n + 1)) (hr : r = (G.X s).castSucc ∨ r = (G.X s).succ) :
      (D r).MovesTo G := by
    apply MovesTo.symm
    refine IsStabilization.movesTo ((isStabilization_iff _ _).mpr (.inr
      (G.isXStabilization_stabilizeX _ _ _ (.inr ?_) ?_)))
    · simp
    · rcases hr with rfl | rfl <;> simp
  have slide (r : Fin (n + 1)) : (D 0).MovesTo (D r) := by
    induction r using Fin.induction with
    | zero => exact .refl _
    | succ k ih =>
      refine ih.trans ?_
      by_cases ho : G.O s = k
      · subst k
        exact (atO _ (.inl rfl)).trans (atO _ (.inr rfl)).symm
      by_cases hx : G.X s = k
      · subst k
        exact (atX _ (.inl rfl)).trans (atX _ (.inr rfl)).symm
      exact (G.isRowCommutation_stabilizeX_succ s ho hx).commutationMovesTo.movesTo
  exact (slide t).symm.trans ((slide _).trans (atO _ (.inl rfl)))

/-- Relabeling the columns carries a column swap to the swap of the new labels. -/
theorem swapColumns_relabelColumns (a b : Fin n) (κ : Equiv.Perm (Fin n)) :
    (G.swapColumns a b).relabelColumns κ = (G.relabelColumns κ).swapColumns (κ a) (κ b) := by
  rw [swapColumns, swapColumns, relabelColumns_relabelColumns, relabelColumns_relabelColumns]
  congr 1
  exact Equiv.ext fun c ↦ (κ.injective.swap_apply a b c).symm

variable {G}

/-- Delete a row joining two successive columns. The other endpoints must be distinct so
that the merged column has disjoint markings. -/
private theorem exists_stabilizeX_castSucc_of_O_eq_X {G : GridDiagram (n + 1)} (s : Fin n)
    (h : G.O s.castSucc = G.X s.succ) (hne : G.X s.castSucc ≠ G.O s.succ) :
    ∃ H : GridDiagram n, H.stabilizeX s.castSucc (G.O s.castSucc) s = G := by
  obtain ⟨o, ho⟩ := GridState.exists_insertPoint_eq (y := G.O) (newColumn := s.castSucc) rfl
  obtain ⟨x, hx⟩ := GridState.exists_insertPoint_eq h.symm
  rw [← GridState.splitPoint_castSucc_eq_insertPoint] at hx
  have hd (i : Fin n) : o i ≠ x i := by
    intro he
    by_cases hi : i = s
    · subst i
      apply hne
      rw [← ho, ← hx, GridState.splitPoint_apply_newColumn, ← Fin.succAbove_castSucc_self s,
        GridState.insertPoint_apply_succAbove, he]
    · apply G.disjoint (s.castSucc.succAbove i)
      rw [← ho, ← hx, GridState.insertPoint_apply_succAbove, GridState.splitPoint_apply_succAbove,
        ite_eq_right hi, he]
  refine ⟨⟨o, x, hd⟩, ?_⟩
  ext1
  · rw [stabilizeX_O]
    exact ho
  · rw [stabilizeX_X]
    exact hx

private theorem movesTo_swapColumns_castSucc_of_O_eq_X {G : GridDiagram (n + 1)} (s : Fin n)
    (h : G.O s.castSucc = G.X s.succ) :
    G.MovesTo (G.swapColumns s.castSucc s.succ) := by
  by_cases he : G.X s.castSucc = G.O s.succ
  · rw [← Fin.finRotate_castSucc]
    apply movesTo_swapColumns
    simp [ColumnsNoninterleaving, Grid.noninterleaving_iff, h, he]
  obtain ⟨H, hH⟩ := exists_stabilizeX_castSucc_of_O_eq_X s h he
  generalize G.O s.castSucc = t at hH
  rw [← hH, stabilizeX_castSucc_swapColumns]
  exact (H.movesTo_stabilizeX_castSucc s t).trans (H.movesTo_stabilizeX_succ s t).symm

/-- Adjacent columns sharing a row, with the `O` in the first column, can be exchanged by
grid moves, including across the vertical seam. -/
private theorem movesTo_swapColumns_of_O_eq_X (a : Fin n) (h : G.O a = G.X (finRotate n a)) :
    G.MovesTo (G.swapColumns a (finRotate n a)) := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    by_cases ha : a = Fin.last n
    · subst a
      cases n with
      | zero => exact (G.disjoint 0 (by omega)).elim
      | succ n =>
        refine G.cyclicColumns_movesTo.trans (MovesTo.trans ?_ (cyclicColumns_movesTo _).symm)
        rw [swapColumns_relabelColumns]
        have hh : (G.relabelColumns (finRotate _)).O (finRotate _ (Fin.last (n + 1))) =
            (G.relabelColumns (finRotate _)).X (finRotate _ (finRotate _ (Fin.last (n + 1)))) := by
          simpa only [relabelColumns_O_apply, relabelColumns_X_apply,
            Equiv.symm_apply_apply] using h
        rw [finRotate_last, ← Fin.castSucc_zero (n := n + 1), Fin.finRotate_castSucc] at hh ⊢
        exact movesTo_swapColumns_castSucc_of_O_eq_X _ hh
    · obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.mpr ha
      rw [Fin.finRotate_castSucc] at h ⊢
      exact movesTo_swapColumns_castSucc_of_O_eq_X s h

/-- Two cyclically adjacent columns can be exchanged whenever their endpoints do not
alternate, even if they share a row. -/
theorem movesTo_swapColumns_of_not_columnsInterleaving (a : Fin n)
    (h : ¬G.ColumnsInterleaving a (finRotate n a)) :
    G.MovesTo (G.swapColumns a (finRotate n a)) := by
  by_cases hn : G.ColumnsNoninterleaving a (finRotate n a)
  · exact G.movesTo_swapColumns a hn
  rw [columnsInterleaving_iff_not_columnsNoninterleaving] at h
  by_cases ho : G.O a = G.X (finRotate n a)
  · exact movesTo_swapColumns_of_O_eq_X a ho
  have hx : G.X a = G.O (finRotate n a) := by tauto
  have hs := movesTo_swapColumns_of_O_eq_X (G := G.swapColumns a (finRotate n a)) a
    (by simp [hx])
  rw [swapColumns_swapColumns] at hs
  exact hs.symm

/-- Two cyclically adjacent rows can be exchanged whenever their endpoints do not alternate,
even if they share a column. -/
theorem movesTo_swapRows_of_not_rowsInterleaving (a : Fin n)
    (h : ¬G.RowsInterleaving a (finRotate n a)) :
    G.MovesTo (G.swapRows a (finRotate n a)) := by
  rw [← movesTo_transpose, swapRows_transpose]
  exact movesTo_swapColumns_of_not_columnsInterleaving a (by simpa using h)

end TauCeti.GridDiagram
