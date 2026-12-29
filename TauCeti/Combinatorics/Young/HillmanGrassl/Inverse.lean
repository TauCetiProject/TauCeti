/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.HillmanGrassl.Basic

/-!
# The inverse of the Hillman–Grassl map

The Hillman–Grassl map sends a reverse plane partition `π` of shape `μ` to a function on the cells
of `μ`. This file constructs its inverse and shows that it recovers `π`, so that the map is
injective. To insert a cell `u = (r, j₀)` into a filling, follow a reverse path:

* start at the last cell of row `r`;
* from the cell `(i, j)` move down if `(i + 1, j) ∈ μ` and the entry there is equal; otherwise move
  left if `j₀ < j`; otherwise stop;

and add one to every entry on it. For a function `a` on the cells, the inverse starts from the zero
filling and inserts each cell `u` of `μ` `a u` times, columns from right to left and, within a
column, from top to bottom. This is the reverse of the order in which the algorithm records cells.
In another order the insertions need not give a filling with image `a`: for the column of two cells,
inserting `(1, 0)` and then `(0, 0)` gives the filling with both entries `1`, whose image is `1` at
`(0, 0)` and `0` at `(1, 0)`.

## Main definitions

* `YoungDiagram.hgRevPath`, `YoungDiagram.hgInsert`: the reverse path from a given cell, and the
  insertion of a cell into a filling.
* `TauCeti.ReversePlanePartition.hgInsertionOrder`: the cells with multiplicities, in the order of
  insertion.
* `TauCeti.ReversePlanePartition.hillmanGrasslInv`: the inverse construction.

## Main results

* `TauCeti.ReversePlanePartition.hgRevPath_hgStep`, `TauCeti.ReversePlanePartition.hgInsert_hgStep`:
  after a step, the reverse path of the recorded cell is the path of the step reversed, and
  inserting that cell undoes the step.
* `TauCeti.ReversePlanePartition.hillmanGrasslInv_hillmanGrassl`: the inverse construction recovers
  a reverse plane partition from its image.
* `TauCeti.ReversePlanePartition.hillmanGrassl_injective`: the Hillman–Grassl map is injective.

## References

* A. P. Hillman and R. M. Grassl, *Reverse plane partitions and tableau hook numbers*,
  J. Combin. Theory Ser. A 21 (1976), 216–221.
* A. H. Morales, I. Pak and G. Panova, *Hook formulas for skew shapes I. q-analogues and
  bijections*, J. Combin. Theory Ser. A 154 (2018), 350–405, §5.1, Definitions 5.1 and 5.3.
* B. E. Sagan, *The Symmetric Group*, 2nd ed., §4.2.
-/

public section

namespace YoungDiagram

variable (μ : YoungDiagram) (f : ℕ → ℕ → ℕ) {i j j₀ : ℕ}

/-! ### Reverse paths and insertion -/

/-- The reverse Hillman–Grassl path in the filling `f` of `μ` from the cell `(i, j)`, bounded by the
column `j₀`: it moves down when the cell below is in `μ` and has an equal entry, otherwise left when
`j₀ < j`, and otherwise stops. -/
def hgRevPath (j₀ i j : ℕ) : List (ℕ × ℕ) :=
  if (i + 1, j) ∈ μ ∧ f (i + 1) j = f i j then (i, j) :: hgRevPath j₀ (i + 1) j
  else if j₀ < j then (i, j) :: hgRevPath j₀ i (j - 1)
  else [(i, j)]
termination_by j + (μ.colLen 0 - i)
decreasing_by
  · have := (mem_iff_lt_colLen.mp (And.left ‹_›)).trans_le (μ.colLen_anti 0 j j.zero_le)
    omega
  · omega

variable {μ f}

theorem hgRevPath_of_eq (hm : (i + 1, j) ∈ μ) (h : f (i + 1) j = f i j) :
    μ.hgRevPath f j₀ i j = (i, j) :: μ.hgRevPath f j₀ (i + 1) j := by
  rw [hgRevPath, ite_eq_left ⟨hm, h⟩]

theorem hgRevPath_succ_of_le (h : (i + 1, j + 1) ∈ μ → f (i + 1) (j + 1) ≠ f i (j + 1))
    (hj : j₀ ≤ j) : μ.hgRevPath f j₀ i (j + 1) = (i, j + 1) :: μ.hgRevPath f j₀ i j := by
  rw [hgRevPath, ite_eq_right (not_and.mpr h), ite_eq_left (Nat.lt_succ_of_le hj),
    Nat.add_sub_cancel]

theorem hgRevPath_of_le (h : (i + 1, j) ∈ μ → f (i + 1) j ≠ f i j) (hj : j ≤ j₀) :
    μ.hgRevPath f j₀ i j = [(i, j)] := by
  rw [hgRevPath, ite_eq_right (not_and.mpr h), ite_eq_right hj.not_gt]

@[simp] theorem hgRevPath_ne_nil (μ : YoungDiagram) (f : ℕ → ℕ → ℕ) (j₀ i j : ℕ) :
    μ.hgRevPath f j₀ i j ≠ [] := by
  grind [hgRevPath]

@[simp] theorem mem_hgRevPath_self (μ : YoungDiagram) (f : ℕ → ℕ → ℕ) (j₀ i j : ℕ) :
    (i, j) ∈ μ.hgRevPath f j₀ i j := by
  grind [hgRevPath]

/-- Every cell of a reverse path lies weakly below and weakly to the left of its start. -/
@[grind →] theorem le_of_mem_hgRevPath {k l : ℕ} (h : (k, l) ∈ μ.hgRevPath f j₀ i j) :
    i ≤ k ∧ l ≤ j := by
  induction i, j using hgRevPath.induct μ f j₀ <;> grind [hgRevPath]

/-- A reverse path from a cell of `μ` stays in `μ`. -/
theorem mem_of_mem_hgRevPath {k l : ℕ} (hm : (i, j) ∈ μ) (h : (k, l) ∈ μ.hgRevPath f j₀ i j) :
    (k, l) ∈ μ := by
  induction i, j using hgRevPath.induct μ f j₀ with
  | case1 i j h' ih => grind [hgRevPath]
  | case2 i j _ _ ih =>
    have := μ.up_left_mem le_rfl (j.sub_le 1) hm
    grind [hgRevPath]
  | case3 i j => grind [hgRevPath]

variable (μ f) in
/-- Insertion of the cell `u` into the filling `f` of `μ`: add one to every entry on the reverse
path from the last cell of the row of `u`, bounded by the column of `u`. -/
def hgInsert (u : ℕ × ℕ) (i j : ℕ) : ℕ :=
  if (i, j) ∈ μ.hgRevPath f u.2 u.1 (μ.rowLen u.1 - 1) then f i j + 1 else f i j

@[grind =] theorem hgInsert_apply (u : ℕ × ℕ) (i j : ℕ) : μ.hgInsert f u i j =
    if (i, j) ∈ μ.hgRevPath f u.2 u.1 (μ.rowLen u.1 - 1) then f i j + 1 else f i j := (rfl)

end YoungDiagram

namespace TauCeti

namespace ReversePlanePartition

variable {μ : YoungDiagram} {π : ReversePlanePartition μ} {i j : ℕ}

/-- For a final part of the path of a step, from `(i, j)`, the reverse path in `π.hgStep` from its
last cell runs back through it to `(i, j)`. -/
private theorem hgRevPath_hgStep_aux (h : π ≠ 0) (hs : π.hgPath i j ⊆ π.hgStartPath) :
    μ.hgRevPath π.hgStep π.hgStartCol (π.hgEndRow i j) (μ.rowLen (π.hgEndRow i j) - 1) =
      (π.hgPath i j).tail.reverse ++ μ.hgRevPath π.hgStep π.hgStartCol i j := by
  have hμ {k l : ℕ} : (k, l) ∈ π.hgStartPath → (k, l) ∈ μ :=
    mem_of_mem_hgPath (colLen_hgStartCol_sub_one_mem h)
  have hij := hs (mem_hgPath_self π i j)
  have hrev (i j : ℕ) : (π.hgPath i j).tail.reverse ++ [(i, j)] = (π.hgPath i j).reverse := by
    rw [← List.reverse_cons, cons_tail_hgPath]
  induction i, j using hgPath_induction π with
  | up i j he ih =>
    rw [hgPath_succ_of_eq he] at hs ⊢
    have hs := List.subset_of_cons_subset hs
    rw [hgEndRow_succ_of_eq he, ih hs (hs (mem_hgPath_self π i j)),
      YoungDiagram.hgRevPath_of_eq (hμ hij) (hgStep_apply_eq_succ hij he).symm,
      List.append_cons, hrev, List.tail_cons]
  | right i j he hm ih =>
    rw [hgPath_of_right_mem he hm] at hs ⊢
    have hs := List.subset_of_cons_subset hs
    have hr := hs (mem_hgPath_self π i (j + 1))
    -- the path of the step has no cell below `(i, j + 1)`, so the entries there differ
    have hne : (i + 1, j + 1) ∈ μ → π.hgStep (i + 1) (j + 1) ≠ π.hgStep i (j + 1) := fun hm' => by
      have := π.col_weak i.le_succ hm'
      have := apply_pos_of_mem_hgStartPath h hr
      have : (i + 1, j + 1) ∉ π.hgStartPath := fun h' =>
        absurd (le_of_mem_hgPath_of_lt hij h' j.lt_succ_self) (by omega)
      grind
    rw [hgEndRow_of_right_mem he hm, ih hs hr,
      YoungDiagram.hgRevPath_succ_of_le hne (le_of_mem_hgPath hij).2,
      List.append_cons, hrev, List.tail_cons]
  | stop i j he hm =>
    have hr : μ.rowLen i - 1 = j := by
      have := hμ hij
      rw [YoungDiagram.mem_iff_lt_rowLen] at hm this
      omega
    simp [hgPath_of_right_notMem he hm, hgEndRow_of_right_notMem he hm, hr]

/-- The reverse path of the recorded cell in `π.hgStep` is the path of the step, reversed. In
particular it ends at the bottom of the column of the recorded cell. -/
theorem hgRevPath_hgStep (h : π ≠ 0) :
    μ.hgRevPath π.hgStep π.hgCell.2 π.hgCell.1 (μ.rowLen π.hgCell.1 - 1) =
      π.hgStartPath.reverse := by
  have hb : (μ.colLen π.hgStartCol - 1 + 1, π.hgStartCol) ∉ μ := by
    rw [YoungDiagram.mem_iff_lt_colLen]
    omega
  rw [hgCell_fst, hgCell_snd, hgRevPath_hgStep_aux h (List.Subset.refl _),
    YoungDiagram.hgRevPath_of_le (fun h => absurd h hb) le_rfl, ← List.reverse_cons,
    cons_tail_hgPath]

/-- Inserting the recorded cell undoes a step. -/
@[simp] theorem hgInsert_hgStep (h : π ≠ 0) : μ.hgInsert π.hgStep π.hgCell = π := by
  funext i j
  rw [YoungDiagram.hgInsert_apply, hgRevPath_hgStep h]
  have := apply_pos_of_mem_hgStartPath h (i := i) (j := j)
  grind

/-! ### The inverse -/

/-- The order of insertion: columns from right to left and, within a column, rows from top to
bottom. -/
private abbrev insertionLinearOrder : LinearOrder (ℕ × ℕ) :=
  LinearOrder.lift' (fun u => toLex (OrderDual.toDual u.2, u.1)) fun u v h => by
    simpa [Prod.ext_iff, and_comm] using h

/-- The cells `u` of `μ`, each repeated `a u` times, in the order in which the inverse of the
Hillman–Grassl map inserts them: columns from right to left and, within a column, rows from top to
bottom. -/
def hgInsertionOrder (a : μ.cells → ℕ) : List (ℕ × ℕ) :=
  (∑ u : μ.cells, Multiset.replicate (a u) u.val).sort insertionLinearOrder.le

theorem pairwise_hgInsertionOrder (a : μ.cells → ℕ) :
    (hgInsertionOrder a).Pairwise fun u v => v.2 < u.2 ∨ v.2 = u.2 ∧ u.1 ≤ v.1 :=
  (Multiset.pairwise_sort _ insertionLinearOrder.le).imp fun h => by
    simpa [eq_comm] using Prod.Lex.toLex_le_toLex.mp h

@[simp] theorem mem_hgInsertionOrder {a : μ.cells → ℕ} {c : ℕ × ℕ} :
    c ∈ hgInsertionOrder a ↔ ∃ u : μ.cells, u.val = c ∧ a u ≠ 0 := by
  simp [hgInsertionOrder, Multiset.mem_sum, Multiset.mem_replicate, and_comm, eq_comm]

@[simp] theorem count_hgInsertionOrder (a : μ.cells → ℕ) (u : μ.cells) :
    (hgInsertionOrder a).count u.val = a u := by
  simp [← Multiset.coe_count, hgInsertionOrder, Multiset.count_sum', Multiset.count_replicate]

@[simp] theorem hgInsertionOrder_zero : hgInsertionOrder (0 : μ.cells → ℕ) = [] := by
  simp [List.eq_nil_iff_forall_not_mem]

/-- The insertion order of the values of the Hillman–Grassl map is the reverse of the order in which
the algorithm records the cells. -/
theorem hgInsertionOrder_hillmanGrassl (π : ReversePlanePartition μ) :
    hgInsertionOrder π.hillmanGrassl = π.hgRecord.reverse := by
  refine List.reverse_eq_iff.mp (hgRecord_eq_of_pairwise
    (List.pairwise_reverse.mpr (pairwise_hgInsertionOrder _)) ?_ ?_).symm
  · simp +contextual
  · simp

/-- The inverse of the Hillman–Grassl map, as a filling: insert the cells `u` of `μ`, each `a u`
times, into the zero filling, in the order `hgInsertionOrder a`. -/
def hillmanGrasslInv (a : μ.cells → ℕ) : ℕ → ℕ → ℕ := (hgInsertionOrder a).foldl μ.hgInsert 0

theorem hillmanGrasslInv_def (a : μ.cells → ℕ) :
    hillmanGrasslInv a = (hgInsertionOrder a).foldl μ.hgInsert 0 := (rfl)

@[simp] theorem hillmanGrasslInv_zero : hillmanGrasslInv (0 : μ.cells → ℕ) = 0 := by
  simp [hillmanGrasslInv_def]

/-- Insertion recovers a reverse plane partition from its image under the Hillman–Grassl map. -/
@[simp] theorem hillmanGrasslInv_hillmanGrassl (π : ReversePlanePartition μ) :
    hillmanGrasslInv π.hillmanGrassl = π := by
  rw [hillmanGrasslInv, hgInsertionOrder_hillmanGrassl, List.foldl_reverse]
  induction π using hgStep_induction with
  | zero => ext; simp
  | step π h ih => rw [hgRecord_of_ne_zero h, List.foldr_cons, ih, hgInsert_hgStep h]

/-- The Hillman–Grassl map is injective. -/
theorem hillmanGrassl_injective : Function.Injective (hillmanGrassl (μ := μ)) := fun π ρ h =>
  DFunLike.coe_injective <| by
    rw [← hillmanGrasslInv_hillmanGrassl π, h, hillmanGrasslInv_hillmanGrassl]

end ReversePlanePartition

end TauCeti
