/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Orientation
import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Acyclic.Contraction
import TauCeti.Algebra.Cluster.ExchangeMatrix.Word.ListComputation
import TauCeti.Data.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

/-!
# Affine tree obstructions for 2-finite exchange diagrams

An exchange diagram carrying the edge weights of an extended Dynkin tree is not 2-finite. This
file proves this for the trees used in the classification of 2-finite tree diagrams:

* **Fixed affine trees**: affine `G₂`, `F₄`, `D₄`, `E₆`, `E₇` and `E₈` are not 2-finite, certified
  by an explicit mutation word evaluated with `TauCeti.listMatrixMutationWord`.
* **Infinite affine tree families**: double-edge paths (affine `Cₙ`), forked double-edge paths
  (affine `Bₙ`), and double-fork paths (affine `Dₙ`) are not 2-finite. The underlying graph of each
  family is a tree, so the proof contracts a degree-two vertex
  (`TauCeti.ExchangeDiagram.IsTwoFinite.exists_contract_degree_two`) and inducts on the length,
  down to affine `C₂`, `B₃` and `D₅`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §9 (Figure 8 lists the extended Dynkin trees).
-/

public section

open Matrix

namespace TauCeti.ExchangeDiagram

/-! ### Fixed affine tree obstructions -/

section FixedAffineTrees

/-- A diagram with the weights of the exchange diagram of `listMatrix n M`, whose graph is a
forest (certified by `hacyc`), is not 2-finite once some mutation word `w` produces an entry
product of absolute value greater than `3`. -/
private theorem not_isTwoFinite_of_listMatrix {n : ℕ} (M : List (List ℤ)) (s : Fin n → ℤ)
    (hs : (listMatrix n M).IsSkewSymmetrizer s)
    (hacyc : ∀ v u w : Fin n, listEntry M v u ≠ 0 → listEntry M v w ≠ 0 →
      u ≤ v → w ≤ v → u = w)
    (w : List (Fin n)) {i j : Fin n} (hij : i ≠ j)
    (hgt : 3 < |listEntry (listMatrixMutationWord n M w) i j *
      listEntry (listMatrixMutationWord n M w) j i|)
    {Γ : ExchangeDiagram (Fin n)} (hw : ∀ a b, Γ.weight a b = hs.diagram.weight a b) :
    ¬Γ.IsTwoFinite := by
  intro hΓ
  have hacycD : hs.diagram.graph.IsAcyclic := by
    rw [hs.diagram_graph]
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq id fun v u w hvu hvw huv hwv ↦ ?_
    rw [← hs.diagram_graph] at hvu hvw
    exact hacyc v u w ((hs.diagram_graph_adj_iff).mp hvu).2
      ((hs.diagram_graph_adj_iff).mp hvw).2 huv hwv
  have hgr : Γ.graph = hs.diagram.graph := by
    ext a b
    rw [graph_adj_iff_weight_pos, hw a b, ← graph_adj_iff_weight_pos]
  obtain ⟨w₀, -, hmut⟩ := exists_isSourceOrSinkWord_mutationWord_eq_of_isAcyclic (hgr ▸ hacycD) hw
  have h2 : hs.diagram.IsTwoFinite := hmut ▸ hΓ.mutationWord w₀
  have hle := (hs.isTwoFinite_diagram_iff.mp h2) w i j hij
  rw [matrixMutationWord_listMatrix] at hle
  exact absurd hle (not_le.mpr hgt)

/-- Edge weights of the affine `G₂` diagram on `Fin 3` (`0 -3- 1 -1- 2`). -/
def affineG2Weight (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 3
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
  else 0

/-- Evaluation formula for `affineG2Weight`. -/
@[simp]
theorem affineG2Weight_apply (i j : Fin 3) :
    affineG2Weight i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 3
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
      else 0 := (rfl)

private def affineG2List : List (List ℤ) :=
  [[0, 3, 0], [-1, 0, 1], [0, -1, 0]]

/-- An exchange diagram carrying the edge weights of affine `G₂` is not 2-finite. -/
theorem not_isTwoFinite_affineG2 {Γ : ExchangeDiagram (Fin 3)}
    (hw : ∀ i j, Γ.weight i j = affineG2Weight i j) : ¬Γ.IsTwoFinite := by
  have hs : (listMatrix 3 affineG2List).IsSkewSymmetrizer ![1, 3, 3] := ⟨by decide, by decide⟩
  refine not_isTwoFinite_of_listMatrix affineG2List ![1, 3, 3] hs (by decide) [1, 0]
    (i := 1) (j := 2) (by decide) (by decide) fun a b ↦ ?_
  rw [hw a b, hs.diagram_weight]
  fin_cases a <;> fin_cases b <;> norm_num [affineG2Weight, listMatrix, listEntry, affineG2List]

/-- Edge weights of the affine `B₃` diagram on `Fin 4` (`0 -1- 1`, `1 -1- 2`, `1 -2- 3`). -/
private def affineB3Weight (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 2
  else 0

private def affineB3List : List (List ℤ) :=
  [[0, 1, 0, 0], [-1, 0, -1, 2], [0, 1, 0, 0], [0, -1, 0, 0]]

/-- An exchange diagram carrying the edge weights of affine `B₃` is not 2-finite. -/
private theorem not_isTwoFinite_affineB3 {Γ : ExchangeDiagram (Fin 4)}
    (hw : ∀ i j, Γ.weight i j = affineB3Weight i j) : ¬Γ.IsTwoFinite := by
  have hs : (listMatrix 4 affineB3List).IsSkewSymmetrizer ![1, 1, 1, 2] := ⟨by decide, by decide⟩
  refine not_isTwoFinite_of_listMatrix affineB3List ![1, 1, 1, 2] hs (by decide) [1, 0, 3]
    (i := 0) (j := 2) (by decide) (by decide) fun a b ↦ ?_
  rw [hw a b, hs.diagram_weight]
  fin_cases a <;> fin_cases b <;> norm_num [affineB3Weight, listMatrix, listEntry, affineB3List]

/-- Edge weights of the affine `F₄` diagram on `Fin 5` (`0 -1- 1 -1- 2 -2- 3 -1- 4`). -/
def affineF4Weight (i j : Fin 5) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 1
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 2
  else 0

/-- Evaluation formula for `affineF4Weight`. -/
@[simp]
theorem affineF4Weight_apply (i j : Fin 5) :
    affineF4Weight i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
          (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 1
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 2
      else 0 := (rfl)

private def affineF4List : List (List ℤ) :=
  [[0, 1, 0, 0, 0], [-1, 0, 1, 0, 0], [0, -1, 0, 2, 0], [0, 0, -1, 0, 1], [0, 0, 0, -1, 0]]

/-- An exchange diagram carrying the edge weights of affine `F₄` is not 2-finite. -/
theorem not_isTwoFinite_affineF4 {Γ : ExchangeDiagram (Fin 5)}
    (hw : ∀ i j, Γ.weight i j = affineF4Weight i j) : ¬Γ.IsTwoFinite := by
  have hs : (listMatrix 5 affineF4List).IsSkewSymmetrizer ![1, 1, 1, 2, 2] := ⟨by decide, by decide⟩
  refine not_isTwoFinite_of_listMatrix affineF4List ![1, 1, 1, 2, 2] hs (by decide) [2, 3, 1, 2, 4]
    (i := 0) (j := 1) (by decide) (by decide) fun a b ↦ ?_
  rw [hw a b, hs.diagram_weight]
  fin_cases a <;> fin_cases b <;> norm_num [affineF4Weight, listMatrix, listEntry, affineF4List]

/-- Edge weights of the affine `D₄` diagram on `Fin 5` (center `0` joined to `1, 2, 3, 4`). -/
def affineD4Weight (i j : Fin 5) : ℝ :=
  if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0

/-- Evaluation formula for `affineD4Weight`. -/
@[simp]
theorem affineD4Weight_apply (i j : Fin 5) :
    affineD4Weight i j = if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0 := (rfl)

private def affineD4List : List (List ℤ) :=
  [[0, -1, -1, 1, 1], [1, 0, 0, 0, 0], [1, 0, 0, 0, 0], [-1, 0, 0, 0, 0], [-1, 0, 0, 0, 0]]

/-- An exchange diagram carrying the edge weights of affine `D₄` is not 2-finite. -/
theorem not_isTwoFinite_affineD4 {Γ : ExchangeDiagram (Fin 5)}
    (hw : ∀ i j, Γ.weight i j = affineD4Weight i j) : ¬Γ.IsTwoFinite := by
  have hs : (listMatrix 5 affineD4List).IsSkewSymmetrizer (fun _ ↦ 1) := ⟨by decide, by decide⟩
  refine not_isTwoFinite_of_listMatrix affineD4List (fun _ ↦ 1) hs (by decide) [0, 1, 3, 4]
    (i := 1) (j := 2) (by decide) (by decide) fun a b ↦ ?_
  rw [hw a b, hs.diagram_weight]
  fin_cases a <;> fin_cases b <;> norm_num [affineD4Weight, listMatrix, listEntry, affineD4List]

/-- Edge weights of the affine `D₅` diagram on `Fin 6` (centers `0` and `3`, leaves `{1,2}` and
`{4,5}`). -/
private def affineD5Weight (i j : Fin 6) : ℝ :=
  if (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3)) ∨
      (i = 3 ∧ (j = 4 ∨ j = 5)) ∨ (j = 3 ∧ (i = 4 ∨ i = 5)) then 1
  else 0

private def affineD5List : List (List ℤ) :=
  [[0, -1, -1, 1, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0],
   [-1, 0, 0, 0, 1, 1], [0, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 0]]

/-- An exchange diagram carrying the edge weights of affine `D₅` is not 2-finite. -/
private theorem not_isTwoFinite_affineD5 {Γ : ExchangeDiagram (Fin 6)}
    (hw : ∀ i j, Γ.weight i j = affineD5Weight i j) : ¬Γ.IsTwoFinite := by
  have hs : (listMatrix 6 affineD5List).IsSkewSymmetrizer (fun _ ↦ 1) := ⟨by decide, by decide⟩
  refine not_isTwoFinite_of_listMatrix affineD5List (fun _ ↦ 1) hs (by decide) [0, 3, 1, 4, 5]
    (i := 1) (j := 2) (by decide) (by decide) fun a b ↦ ?_
  rw [hw a b, hs.diagram_weight]
  fin_cases a <;> fin_cases b <;> norm_num [affineD5Weight, listMatrix, listEntry, affineD5List]

/-- Edge weights of the affine `E₆` diagram on `Fin 7` (center `0`, arms `1-2`, `3-4`, `5-6`). -/
def affineE6Weight (i j : Fin 7) : ℝ :=
  if (i = 0 ∧ (j = 1 ∨ j = 3 ∨ j = 5)) ∨ (j = 0 ∧ (i = 1 ∨ i = 3 ∨ i = 5)) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
      (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) then 1
  else 0

/-- Evaluation formula for `affineE6Weight`. -/
@[simp]
theorem affineE6Weight_apply (i j : Fin 7) :
    affineE6Weight i j =
      if (i = 0 ∧ (j = 1 ∨ j = 3 ∨ j = 5)) ∨ (j = 0 ∧ (i = 1 ∨ i = 3 ∨ i = 5)) ∨
          (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
          (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) then 1
      else 0 := (rfl)

private def affineE6List : List (List ℤ) :=
  [[0, -1, 0, 1, 0, 1, 0], [1, 0, -1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0],
   [-1, 0, 0, 0, 1, 0, 0], [0, 0, 0, -1, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 1],
   [0, 0, 0, 0, 0, -1, 0]]

/-- An exchange diagram carrying the edge weights of affine `E₆` is not 2-finite. -/
theorem not_isTwoFinite_affineE6 {Γ : ExchangeDiagram (Fin 7)}
    (hw : ∀ i j, Γ.weight i j = affineE6Weight i j) : ¬Γ.IsTwoFinite := by
  have hs : (listMatrix 7 affineE6List).IsSkewSymmetrizer (fun _ ↦ 1) := ⟨by decide, by decide⟩
  refine not_isTwoFinite_of_listMatrix affineE6List (fun _ ↦ 1) hs (by decide)
    [0, 3, 5, 1, 0, 4, 6] (i := 1) (j := 2) (by decide) (by decide) fun a b ↦ ?_
  rw [hw a b, hs.diagram_weight]
  fin_cases a <;> fin_cases b <;> norm_num [affineE6Weight, listMatrix, listEntry, affineE6List]

/-- Edge weights of the affine `E₇` diagram on `Fin 8` (center `0`, arms `1`, `2-3-4`, `5-6-7`). -/
def affineE7Weight (i j : Fin 8) : ℝ :=
  if (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 5)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 5)) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
      (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) ∨ (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) then 1
  else 0

/-- Evaluation formula for `affineE7Weight`. -/
@[simp]
theorem affineE7Weight_apply (i j : Fin 8) :
    affineE7Weight i j =
      if (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 5)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 5)) ∨
          (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
          (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) ∨ (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) then 1
      else 0 := (rfl)

private def affineE7List : List (List ℤ) :=
  [[0, -1, -1, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, -1, 0, 0, 0, 0],
   [0, 0, 1, 0, -1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 0, 0, -1, 0]]

/-- An exchange diagram carrying the edge weights of affine `E₇` is not 2-finite. -/
theorem not_isTwoFinite_affineE7 {Γ : ExchangeDiagram (Fin 8)}
    (hw : ∀ i j, Γ.weight i j = affineE7Weight i j) : ¬Γ.IsTwoFinite := by
  have hs : (listMatrix 8 affineE7List).IsSkewSymmetrizer (fun _ ↦ 1) := ⟨by decide, by decide⟩
  refine not_isTwoFinite_of_listMatrix affineE7List (fun _ ↦ 1) hs (by decide)
    [0, 2, 1, 5, 6, 0, 3, 1, 6, 4] (i := 1) (j := 7) (by decide) (by decide) fun a b ↦ ?_
  rw [hw a b, hs.diagram_weight]
  fin_cases a <;> fin_cases b <;> norm_num [affineE7Weight, listMatrix, listEntry, affineE7List]

/-- Edge weights of the affine `E₈` diagram on `Fin 9` (center `0`, arms `1`, `2-3`,
`4-5-6-7-8`). -/
def affineE8Weight (i j : Fin 9) : ℝ :=
  if (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 4)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 4)) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
      (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) ∨ (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) ∨
      (i = 7 ∧ j = 8) ∨ (i = 8 ∧ j = 7) then 1
  else 0

/-- Evaluation formula for `affineE8Weight`. -/
@[simp]
theorem affineE8Weight_apply (i j : Fin 9) :
    affineE8Weight i j =
      if (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 4)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 4)) ∨
          (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
          (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) ∨ (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) ∨
          (i = 7 ∧ j = 8) ∨ (i = 8 ∧ j = 7) then 1
      else 0 := (rfl)

private def affineE8List : List (List ℤ) :=
  [[0, -1, -1, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, -1, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, -1, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, -1, 0, 1, 0], [0, 0, 0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 0, 0, 0, -1, 0]]

/-- An exchange diagram carrying the edge weights of affine `E₈` is not 2-finite. -/
theorem not_isTwoFinite_affineE8 {Γ : ExchangeDiagram (Fin 9)}
    (hw : ∀ i j, Γ.weight i j = affineE8Weight i j) : ¬Γ.IsTwoFinite := by
  have hs : (listMatrix 9 affineE8List).IsSkewSymmetrizer (fun _ ↦ 1) := ⟨by decide, by decide⟩
  refine not_isTwoFinite_of_listMatrix affineE8List (fun _ ↦ 1) hs (by decide)
    [0, 4, 1, 5, 6, 2, 3, 7, 8, 1, 4, 6, 7, 0, 7, 8, 2]
    (i := 3) (j := 4) (by decide) (by decide) fun a b ↦ ?_
  rw [hw a b, hs.diagram_weight]
  fin_cases a <;> fin_cases b <;> norm_num [affineE8Weight, listMatrix, listEntry, affineE8List]

end FixedAffineTrees

/-! ### Infinite affine tree families via degree-two contraction -/

section InfiniteAffineTrees

/-- Symmetrize an upper-triangular weight specification on `Fin m`. -/
private def symmFinWeight {m : ℕ} (f : ℕ → ℕ → ℝ) (i j : Fin m) : ℝ :=
  if i.val < j.val then f i.val j.val
  else if j.val < i.val then f j.val i.val
  else 0

private theorem symmFinWeight_symm {m : ℕ} (f : ℕ → ℕ → ℝ) (i j : Fin m) :
    symmFinWeight f j i = symmFinWeight f i j := by
  dsimp [symmFinWeight]
  split_ifs <;> first | rfl | omega

private theorem symmFinWeight_self {m : ℕ} (f : ℕ → ℕ → ℝ) (i : Fin m) :
    symmFinWeight f i i = 0 := by
  simp [symmFinWeight]

private theorem symmFinWeight_of_lt {m : ℕ} (f : ℕ → ℕ → ℝ) {i j : Fin m} (h : i.val < j.val) :
    symmFinWeight f i j = f i.val j.val := by
  simp [symmFinWeight, h]

/-- A diagram whose weights symmetrize `f` is acyclic when, for every `j`, at most one `i < j`
has `f i j ≠ 0`: each vertex then has at most one neighbour of smaller index. -/
private theorem isAcyclic_of_weight_eq_symmFinWeight {m : ℕ} {f : ℕ → ℕ → ℝ}
    {Γ : ExchangeDiagram (Fin m)} (hw : ∀ i j, Γ.weight i j = symmFinWeight f i j)
    (hf : ∀ i i' j : ℕ, i < j → i' < j → f i j ≠ 0 → f i' j ≠ 0 → i = i') :
    Γ.graph.IsAcyclic := by
  refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun x : Fin m ↦ x.val)
    fun v u w hvu hvw huv hwv ↦ Fin.ext ?_
  have hu : u.val < v.val := lt_of_le_of_ne huv fun h ↦ Γ.graph.ne_of_adj hvu (Fin.ext h).symm
  have hw' : w.val < v.val := lt_of_le_of_ne hwv fun h ↦ Γ.graph.ne_of_adj hvw (Fin.ext h).symm
  rw [graph_adj_iff_weight_pos, hw, symmFinWeight_symm, symmFinWeight_of_lt f hu] at hvu
  rw [graph_adj_iff_weight_pos, hw, symmFinWeight_symm, symmFinWeight_of_lt f hw'] at hvw
  exact hf _ _ _ hu hw' hvu.ne' hvw.ne'

/-- Degree-two contraction (`TauCeti.ExchangeDiagram.IsTwoFinite.exists_contract_degree_two`) at
a vertex `k` of `Fin (m + 1)`, reindexed to `Fin m` via `finSuccAboveEquiv`. -/
private theorem exists_contract_fin {m : ℕ} {Γ : ExchangeDiagram (Fin (m + 1))}
    (hΓ : Γ.IsTwoFinite) (hacyc : Γ.graph.IsAcyclic) (k a b : Fin (m + 1)) (hab : a ≠ b)
    (hnb : ∀ x, Γ.graph.Adj k x ↔ x = a ∨ x = b) :
    ∃ Γ' : ExchangeDiagram (Fin m), Γ'.IsTwoFinite ∧
      ∀ i j : Fin m, Γ'.weight i j =
        if (k.succAbove i = a ∧ k.succAbove j = b) ∨ (k.succAbove i = b ∧ k.succAbove j = a)
        then Γ.weight a k * Γ.weight k b
        else Γ.weight (k.succAbove i) (k.succAbove j) := by
  obtain ⟨Γ₀, hΓ₀, -, hw₀⟩ := hΓ.exists_contract_degree_two hacyc hab hnb
  let e : Fin m ≃ {x : Fin (m + 1) // x ≠ k} := finSuccAboveEquiv k
  refine ⟨Γ₀.subdiagram e, hΓ₀.subdiagram e.injective, fun i j ↦ ?_⟩
  rw [subdiagram_weight]
  convert hw₀ (e i) (e j) <;> simp [e, finSuccAboveEquiv_apply]

private theorem contract_symmFinWeight {m : ℕ} {Γ : ExchangeDiagram (Fin (m + 1))}
    {Γ' : ExchangeDiagram (Fin m)} {f g : ℕ → ℕ → ℝ} {k a b : Fin (m + 1)} {c : ℝ}
    (hak : a.val < k.val) (hkb : k.val < b.val) (hmul : f a.val k.val * f k.val b = c)
    (hw : ∀ x y, Γ.weight x y = symmFinWeight f x y)
    (hw' : ∀ i j : Fin m, Γ'.weight i j =
      if (k.succAbove i = a ∧ k.succAbove j = b) ∨ (k.succAbove i = b ∧ k.succAbove j = a)
      then Γ.weight a k * Γ.weight k b
      else Γ.weight (k.succAbove i) (k.succAbove j))
    (hnat : ∀ i j : Fin m, i.val < j.val →
      (if (if i.val < k.val then i.val else i.val + 1) = a.val ∧
          (if j.val < k.val then j.val else j.val + 1) = b.val
       then c
       else f (if i.val < k.val then i.val else i.val + 1)
         (if j.val < k.val then j.val else j.val + 1)) = g i.val j.val) :
    ∀ i j : Fin m, Γ'.weight i j = symmFinWeight g i j := by
  refine Γ'.weight_eq_of_forall_lt (symmFinWeight_symm g) (symmFinWeight_self g)
    fun i j hij ↦ ?_
  rw [symmFinWeight_of_lt g hij]
  have hlt : (k.succAbove i).val < (k.succAbove j).val :=
    Fin.succAbove_lt_succAbove_iff.mpr (Fin.lt_def.mpr hij)
  rw [hw' i j, hw a k, symmFinWeight_of_lt f hak, hw k b, symmFinWeight_of_lt f hkb, hmul,
    hw (k.succAbove i) (k.succAbove j), symmFinWeight_of_lt f hlt]
  have hno : ¬(k.succAbove i = b ∧ k.succAbove j = a) := fun ⟨hi, hj⟩ ↦ by
    rw [hi, hj] at hlt
    omega
  simp only [hno, or_false]
  simp only [Fin.ext_iff, Fin.val_succAbove]
  exact hnat i j hij

/-- Contract a degree-two vertex `k` with unique neighbours `a < k < b` in an acyclic diagram whose
weights symmetrize `f`, reducing `¬Γ.IsTwoFinite` to the contracted weight specification `g` on
`Fin m`. -/
private theorem not_isTwoFinite_of_contract_symmFinWeight {m : ℕ}
    {Γ : ExchangeDiagram (Fin (m + 1))} {f g : ℕ → ℕ → ℝ} (a k b : ℕ)
    (hak : a < k) (hkb : k < b) (hb : b < m + 1) {c : ℝ}
    (hw : ∀ x y, Γ.weight x y = symmFinWeight f x y)
    (hih : ∀ {Γ' : ExchangeDiagram (Fin m)},
      (∀ i j, Γ'.weight i j = symmFinWeight g i j) → ¬Γ'.IsTwoFinite)
    (hacyc_f : ∀ i i' j : ℕ, i < j → i' < j → f i j ≠ 0 → f i' j ≠ 0 → i = i')
    (hfak : 0 < f a k) (hfkb : 0 < f k b)
    (hgt : ∀ x : ℕ, k < x → f k x ≠ 0 → x = b)
    (hmul : f a k * f k b = c)
    (hnat : ∀ i j : ℕ, i < j → j < m →
      (if (if i < k then i else i + 1) = a ∧ (if j < k then j else j + 1) = b then c
       else f (if i < k then i else i + 1) (if j < k then j else j + 1)) = g i j) :
    ¬Γ.IsTwoFinite := by
  intro hΓ
  have hacyc : Γ.graph.IsAcyclic := isAcyclic_of_weight_eq_symmFinWeight hw hacyc_f
  let va : Fin (m + 1) := ⟨a, by omega⟩
  let vk : Fin (m + 1) := ⟨k, by omega⟩
  let vb : Fin (m + 1) := ⟨b, by omega⟩
  have hnb : ∀ x : Fin (m + 1), Γ.graph.Adj vk x ↔ x = va ∨ x = vb := fun x ↦ by
    rw [graph_adj_iff_weight_pos, hw]
    constructor
    · intro hpos
      rcases lt_trichotomy x.val k with hx | hx | hx
      · rw [symmFinWeight_symm, symmFinWeight_of_lt f hx] at hpos
        exact Or.inl (Fin.ext (hacyc_f x.val a k hx hak hpos.ne' hfak.ne'))
      · exfalso
        have hxk : vk = x := Fin.ext hx.symm
        rw [hxk, symmFinWeight_self] at hpos
        exact lt_irrefl _ hpos
      · rw [symmFinWeight_of_lt f hx] at hpos
        exact Or.inr (Fin.ext (hgt x.val hx hpos.ne'))
    · rintro (rfl | rfl)
      · rw [symmFinWeight_symm, symmFinWeight_of_lt f hak]
        exact hfak
      · rw [symmFinWeight_of_lt f hkb]
        exact hfkb
  obtain ⟨Γ', hΓ', hw'⟩ := exists_contract_fin hΓ hacyc vk va vb
    (by simp [Fin.ext_iff, va, vb]; omega) hnb
  exact hih (contract_symmFinWeight hak hkb hmul hw hw' fun i j hij ↦
    hnat i.val j.val hij j.isLt) hΓ'

/-- Edge weights of a path of `n + 3` vertices whose two end edges have weight `2` and whose
interior edges have weight `1`. -/
def twoDoubleEdgePathWeight (n : ℕ) : Fin (n + 3) → Fin (n + 3) → ℝ :=
  symmFinWeight fun i j ↦
    if j = i + 1 then (if i = 0 ∨ i = n + 1 then 2 else 1) else 0

/-- Reversing arguments leaves `twoDoubleEdgePathWeight` unchanged. -/
theorem twoDoubleEdgePathWeight_symm (n : ℕ) (i j : Fin (n + 3)) :
    twoDoubleEdgePathWeight n j i = twoDoubleEdgePathWeight n i j :=
  symmFinWeight_symm _ i j

/-- Diagonal weights of `twoDoubleEdgePathWeight` vanish. -/
@[simp]
theorem twoDoubleEdgePathWeight_self (n : ℕ) (i : Fin (n + 3)) :
    twoDoubleEdgePathWeight n i i = 0 :=
  symmFinWeight_self _ i

/-- Explicit formula for `twoDoubleEdgePathWeight` when `i.val < j.val`. -/
theorem twoDoubleEdgePathWeight_of_lt (n : ℕ) {i j : Fin (n + 3)} (h : i.val < j.val) :
    twoDoubleEdgePathWeight n i j =
      if j.val = i.val + 1 then (if i.val = 0 ∨ i.val = n + 1 then 2 else 1) else 0 :=
  symmFinWeight_of_lt _ h

/-- An exchange diagram carrying the edge weights of a two-double-edge path is not 2-finite. -/
theorem not_isTwoFinite_twoDoubleEdgePath :
    ∀ (n : ℕ) {Γ : ExchangeDiagram (Fin (n + 3))},
      (∀ i j, Γ.weight i j = twoDoubleEdgePathWeight n i j) → ¬Γ.IsTwoFinite
  | 0, Γ, hw, hΓ => by
    have h01 : Γ.graph.Adj 0 1 := (Γ.graph_adj_iff_weight_pos 0 1).mpr (by
      rw [hw]; norm_num [twoDoubleEdgePathWeight, symmFinWeight])
    have h12 : Γ.graph.Adj 1 2 := (Γ.graph_adj_iff_weight_pos 1 2).mpr (by
      rw [hw]; norm_num [twoDoubleEdgePathWeight, symmFinWeight])
    have h02 : ¬Γ.graph.Adj 0 2 := by
      rw [graph_adj_iff_weight_pos, hw]; norm_num [twoDoubleEdgePathWeight, symmFinWeight]
    have hmul := hΓ.mul_weight_le_three_of_not_adj h01 h12 (by decide) h02
    rw [hw 0 1, hw 1 2] at hmul
    norm_num [twoDoubleEdgePathWeight, symmFinWeight] at hmul
  | n + 1, Γ, hw, hΓ =>
    not_isTwoFinite_of_contract_symmFinWeight 0 1 2 (by omega) (by omega) (by omega) (c := 2)
      hw (fun hw' ↦ not_isTwoFinite_twoDoubleEdgePath n hw')
      (fun _ _ _ _ _ h h' ↦ by
        split_ifs at h h' <;> first | omega | exact absurd rfl h | exact absurd rfl h')
      (by norm_num) (by split_ifs <;> first | (exfalso; omega) | norm_num)
      (fun _ _ h ↦ by split_ifs at h <;> first | omega | exact absurd rfl h)
      (by split_ifs <;> first | (exfalso; (try rw [false_or] at *); omega) | norm_num)
      (fun _ _ _ _ ↦ by split_ifs <;> first | (exfalso; (try rw [false_or] at *); omega) | rfl)
      hΓ

/-- Edge weights of a forked double-edge tree on `n + 4` vertices: center `0` with leaves `1, 2`
and a chain `0 - 3 - 4 - ⋯ - (n + 3)` ending in a double edge. -/
def forkedDoubleEdgeWeight (n : ℕ) : Fin (n + 4) → Fin (n + 4) → ℝ :=
  symmFinWeight fun i j ↦
    if i = 0 ∧ (j = 1 ∨ j = 2) then 1
    else if i = 0 ∧ j = 3 then (if n = 0 then 2 else 1)
    else if 3 ≤ i ∧ j = i + 1 then (if j = n + 3 then 2 else 1)
    else 0

/-- Reversing arguments leaves `forkedDoubleEdgeWeight` unchanged. -/
theorem forkedDoubleEdgeWeight_symm (n : ℕ) (i j : Fin (n + 4)) :
    forkedDoubleEdgeWeight n j i = forkedDoubleEdgeWeight n i j :=
  symmFinWeight_symm _ i j

/-- Diagonal weights of `forkedDoubleEdgeWeight` vanish. -/
@[simp]
theorem forkedDoubleEdgeWeight_self (n : ℕ) (i : Fin (n + 4)) :
    forkedDoubleEdgeWeight n i i = 0 :=
  symmFinWeight_self _ i

/-- Explicit formula for `forkedDoubleEdgeWeight` when `i.val < j.val`. -/
theorem forkedDoubleEdgeWeight_of_lt (n : ℕ) {i j : Fin (n + 4)} (h : i.val < j.val) :
    forkedDoubleEdgeWeight n i j =
      if i.val = 0 ∧ (j.val = 1 ∨ j.val = 2) then 1
      else if i.val = 0 ∧ j.val = 3 then (if n = 0 then 2 else 1)
      else if 3 ≤ i.val ∧ j.val = i.val + 1 then (if j.val = n + 3 then 2 else 1)
      else 0 :=
  symmFinWeight_of_lt _ h

/-- An exchange diagram carrying the edge weights of a forked double-edge tree is not 2-finite. -/
theorem not_isTwoFinite_forkedDoubleEdge :
    ∀ (n : ℕ) {Γ : ExchangeDiagram (Fin (n + 4))},
      (∀ i j, Γ.weight i j = forkedDoubleEdgeWeight n i j) → ¬Γ.IsTwoFinite
  | 0, Γ, hw, hΓ => by
    let σ : Fin 4 ≃ Fin 4 := Equiv.swap 0 1
    refine not_isTwoFinite_affineB3 (Γ := Γ.subdiagram σ) (fun i j ↦ ?_) (hΓ.subdiagram σ.injective)
    rw [subdiagram_weight, hw]
    fin_cases i <;> fin_cases j <;>
      simp [σ, Equiv.swap_apply_def, forkedDoubleEdgeWeight, symmFinWeight, affineB3Weight]
  | n + 1, Γ, hw, hΓ =>
    not_isTwoFinite_of_contract_symmFinWeight 0 3 4 (by omega) (by omega) (by omega)
      (c := if n = 0 then 2 else 1) hw (fun hw' ↦ not_isTwoFinite_forkedDoubleEdge n hw')
      (fun _ _ _ _ _ h h' ↦ by
        split_ifs at h h' <;> first | omega | exact absurd rfl h | exact absurd rfl h')
      (by split_ifs <;> first | (exfalso; omega) | norm_num)
      (by split_ifs <;> first | (exfalso; omega) | norm_num)
      (fun _ _ h ↦ by split_ifs at h <;> first | omega | exact absurd rfl h)
      (by split_ifs <;> first | (exfalso; omega) | norm_num)
      (fun _ _ _ _ ↦ by split_ifs <;> first | (exfalso; omega) | rfl)
      hΓ

/-- Edge weights of a double-fork tree on `n + 6` vertices: centers `0` and `n + 3` joined by a
chain `0 - 3 - 4 - ⋯ - (n + 3)`, with leaves `{1, 2}` at `0` and `{n + 4, n + 5}` at `n + 3`. -/
def doubleForkWeight (n : ℕ) : Fin (n + 6) → Fin (n + 6) → ℝ :=
  symmFinWeight fun i j ↦
    if (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨
        (3 ≤ i ∧ j = i + 1 ∧ i < n + 3) ∨
        (i = n + 3 ∧ (j = n + 4 ∨ j = n + 5)) then 1
    else 0

/-- Reversing arguments leaves `doubleForkWeight` unchanged. -/
theorem doubleForkWeight_symm (n : ℕ) (i j : Fin (n + 6)) :
    doubleForkWeight n j i = doubleForkWeight n i j :=
  symmFinWeight_symm _ i j

/-- Diagonal weights of `doubleForkWeight` vanish. -/
@[simp]
theorem doubleForkWeight_self (n : ℕ) (i : Fin (n + 6)) :
    doubleForkWeight n i i = 0 :=
  symmFinWeight_self _ i

/-- Explicit formula for `doubleForkWeight` when `i.val < j.val`. -/
theorem doubleForkWeight_of_lt (n : ℕ) {i j : Fin (n + 6)} (h : i.val < j.val) :
    doubleForkWeight n i j =
      if (i.val = 0 ∧ (j.val = 1 ∨ j.val = 2 ∨ j.val = 3)) ∨
          (3 ≤ i.val ∧ j.val = i.val + 1 ∧ i.val < n + 3) ∨
          (i.val = n + 3 ∧ (j.val = n + 4 ∨ j.val = n + 5)) then 1
      else 0 :=
  symmFinWeight_of_lt _ h

/-- An exchange diagram carrying the edge weights of a double-fork tree is not 2-finite. -/
theorem not_isTwoFinite_doubleFork :
    ∀ (n : ℕ) {Γ : ExchangeDiagram (Fin (n + 6))},
      (∀ i j, Γ.weight i j = doubleForkWeight n i j) → ¬Γ.IsTwoFinite
  | 0, Γ, hw, hΓ => by
    refine not_isTwoFinite_affineD5 (Γ := Γ) (fun i j ↦ ?_) hΓ
    rw [hw]
    fin_cases i <;> fin_cases j <;>
      norm_num [doubleForkWeight, symmFinWeight, affineD5Weight]
  | n + 1, Γ, hw, hΓ =>
    not_isTwoFinite_of_contract_symmFinWeight 0 3 4 (by omega) (by omega) (by omega) (c := 1)
      hw (fun hw' ↦ not_isTwoFinite_doubleFork n hw')
      (fun _ _ _ _ _ h h' ↦ by
        split_ifs at h h' <;> first | omega | exact absurd rfl h | exact absurd rfl h')
      (by norm_num) (by split_ifs <;> first | omega | norm_num)
      (fun _ _ h ↦ by split_ifs at h <;> first | omega | exact absurd rfl h)
      (by split_ifs <;> first | omega | norm_num)
      (fun _ _ _ _ ↦ by split_ifs <;> first | (exfalso; omega) | rfl)
      hΓ

end InfiniteAffineTrees

end TauCeti.ExchangeDiagram
