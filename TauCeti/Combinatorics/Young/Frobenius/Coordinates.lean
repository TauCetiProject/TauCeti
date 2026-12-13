/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Durfee
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.Interlacing

/-!
# Frobenius coordinates and hook diagrams

Let `r` be the Durfee size of a Young diagram `μ`, the number of its diagonal cells `(i, i)`. The
*Frobenius coordinates* of `μ` are the pairs `(aᵢ | bᵢ)` for `i < r`, where `aᵢ` is the arm length
and `bᵢ` the leg length of the diagonal cell `(i, i)`: the number of cells of `μ` strictly to its
right and strictly below it. This file proves the four basic facts about them:

* both sequences are strictly decreasing;
* `|μ| = r + ∑ᵢ aᵢ + ∑ᵢ bᵢ`, since the hooks of the diagonal cells partition `μ`;
* the coordinates determine `μ`: a cell `(i, j)` with `i ≤ j` lies in `μ` exactly when `i < r` and
  `j ≤ i + aᵢ`, and symmetrically below the diagonal;
* transposition exchanges the two sequences.

The *hook diagram* `(a | b)` has one row of `a + 1` cells and `b` further cells in its first
column; it is the diagram with the single pair of Frobenius coordinates `(a | b)`. The diagram of
the partition `(1ⁿ⁺¹)` is the hook `(0 | n)`, the diagram of `(n + 1)` is `(n | 0)`, and the
diagrams interlaced by the column `(0 | b)` (those `μ` for which the skew shape `μ / (0 | b)` is a
horizontal strip) are exactly the hooks `(a | b + 1)` and `(a | b)`. This is the form of the Pieri
rule from which the hook Schur functions are computed.

## Main definitions

* `YoungDiagram.frobeniusCoordinates`: the list of Frobenius coordinates of a diagram.
* `TauCeti.hookDiagram a b`: the hook diagram `(a | b)`.

## Main results

* `YoungDiagram.sortedGT_map_fst_frobeniusCoordinates`,
  `YoungDiagram.sortedGT_map_snd_frobeniusCoordinates`: both coordinate sequences are strictly
  decreasing.
* `YoungDiagram.card_eq_durfeeSize_add_sum_armLength_add_sum_legLength`:
  `|μ| = r + ∑ᵢ aᵢ + ∑ᵢ bᵢ`.
* `YoungDiagram.frobeniusCoordinates_injective`: the coordinates determine the diagram.
* `YoungDiagram.frobeniusCoordinates_transpose`: transposition swaps the two sequences.
* `TauCeti.frobeniusCoordinates_hookDiagram`: the hook `(a | b)` has Frobenius coordinates
  `(a | b)`.
* `TauCeti.interlacedBy_hookDiagram_zero_iff`: the diagrams interlaced by a column.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 1, where the Frobenius notation `(a₁, …, a_r | b₁, …, b_r)` is introduced.
-/

public section

open Finset

namespace YoungDiagram

variable (μ : YoungDiagram)

/-! ### Diagonal arms and legs -/

/-- The arm lengths of the diagonal cells strictly decrease down the diagonal. -/
theorem armLength_diag_lt_armLength_diag {i j : ℕ} (hij : i < j) (hj : j < μ.durfeeSize) :
    armLength μ (j, j) < armLength μ (i, i) := by
  have hjj : j < μ.rowLen j := mem_iff_lt_rowLen.mp ((μ.mk_mem_iff_lt_durfeeSize j).mpr hj)
  have hrow := μ.rowLen_anti i j hij.le
  simp only [armLength_def]
  omega

/-- The diagonal arm lengths form a strictly decreasing function on the diagonal indices. -/
theorem strictAntiOn_armLength_diag :
    StrictAntiOn (fun k ↦ armLength μ (k, k)) (Set.Iio μ.durfeeSize) :=
  fun _ _ _ hj hij ↦ μ.armLength_diag_lt_armLength_diag hij hj

/-- The leg lengths of the diagonal cells strictly decrease down the diagonal. -/
theorem legLength_diag_lt_legLength_diag {i j : ℕ} (hij : i < j) (hj : j < μ.durfeeSize) :
    legLength μ (j, j) < legLength μ (i, i) := by
  have h := μ.transpose.armLength_diag_lt_armLength_diag hij (by rwa [durfeeSize_transpose])
  rwa [armLength_transpose, armLength_transpose, Prod.swap_prod_mk, Prod.swap_prod_mk] at h

/-- The arm lengths of the diagonal cells are pairwise distinct. -/
theorem injOn_armLength_diag : Set.InjOn (fun i ↦ armLength μ (i, i)) (Set.Iio μ.durfeeSize) := by
  intro i hi j hj hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (μ.armLength_diag_lt_armLength_diag h hj).ne'
  · exact h
  · exact absurd hij (μ.armLength_diag_lt_armLength_diag h hi).ne

/-- The leg lengths of the diagonal cells are pairwise distinct. -/
theorem injOn_legLength_diag : Set.InjOn (fun i ↦ legLength μ (i, i)) (Set.Iio μ.durfeeSize) := by
  have h := μ.transpose.injOn_armLength_diag
  simp only [armLength_transpose, Prod.swap_prod_mk, durfeeSize_transpose] at h
  exact h

/-- **A cell on or above the diagonal** lies in the diagram exactly when its row meets the
diagonal inside the diagram and the cell is within the arm of that diagonal cell. -/
theorem mk_mem_iff_of_le {i j : ℕ} (h : i ≤ j) :
    (i, j) ∈ μ ↔ i < μ.durfeeSize ∧ j ≤ i + armLength μ (i, i) := by
  rw [← mk_mem_iff_lt_durfeeSize, armLength_def, mem_iff_lt_rowLen, mem_iff_lt_rowLen]
  dsimp only
  omega

/-- **A cell on or below the diagonal** lies in the diagram exactly when its column meets the
diagonal inside the diagram and the cell is within the leg of that diagonal cell. -/
theorem mk_mem_iff_of_ge {i j : ℕ} (h : j ≤ i) :
    (i, j) ∈ μ ↔ j < μ.durfeeSize ∧ i ≤ j + legLength μ (j, j) := by
  have h' := μ.transpose.mk_mem_iff_of_le h
  rwa [mem_transpose, durfeeSize_transpose, armLength_transpose, Prod.swap_prod_mk,
    Prod.swap_prod_mk] at h'

/-- The cells of a diagram whose smaller coordinate is `k` form the hook of the diagonal cell
`(k, k)`, when that cell lies in the diagram. -/
private theorem filter_min_eq_hook {k : ℕ} (hk : k < μ.durfeeSize) :
    μ.cells.filter (fun c ↦ min c.1 c.2 = k) = hook μ (k, k) := by
  have hkk := (μ.mk_mem_iff_lt_durfeeSize k).mpr hk
  ext ⟨i, j⟩
  simp only [mem_filter, mem_cells, mem_hook, Prod.mk.injEq]
  constructor
  · rintro ⟨hij, rfl⟩
    rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inr (Or.inl ⟨hij, by simp [h.le], by simp [h.le, h]⟩)
    · exact Or.inl ⟨by simp, by simp⟩
    · exact Or.inr (Or.inr ⟨hij, by simp [h.le], by simp [h.le, h]⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨hij, rfl, h⟩ | ⟨hij, rfl, h⟩) <;> simp_all [le_of_lt]

/-- **The hooks of the diagonal cells partition the diagram**: the number of cells is the sum of
the hook lengths of the diagonal cells. -/
theorem card_eq_sum_hookLength_diag :
    μ.card = ∑ i ∈ range μ.durfeeSize, hookLength μ (i, i) := by
  rw [YoungDiagram.card, card_eq_sum_card_fiberwise (f := fun c ↦ min c.1 c.2)
    (t := range μ.durfeeSize)]
  · exact sum_congr rfl fun k hk ↦ by rw [filter_min_eq_hook μ (mem_range.mp hk), card_hook]
  · rintro ⟨i, j⟩ hc
    rw [mem_coe, mem_range, ← mk_mem_iff_lt_durfeeSize]
    exact μ.up_left_mem (min_le_left i j) (min_le_right i j) hc

/-- **The size of a diagram in Frobenius coordinates**: `|μ| = r + ∑ᵢ aᵢ + ∑ᵢ bᵢ`, where `r` is
the Durfee size and `aᵢ`, `bᵢ` are the arm and leg lengths of the diagonal cell `(i, i)`. -/
theorem card_eq_durfeeSize_add_sum_armLength_add_sum_legLength :
    μ.card = μ.durfeeSize + ∑ i ∈ range μ.durfeeSize, armLength μ (i, i) +
      ∑ i ∈ range μ.durfeeSize, legLength μ (i, i) := by
  simp only [card_eq_sum_hookLength_diag, hookLength_def, sum_add_distrib, sum_const, card_range,
    smul_eq_mul, mul_one]
  omega

/-! ### The Frobenius coordinates -/

/-- The **Frobenius coordinates** of a Young diagram: for each diagonal cell `(i, i)` of the
diagram, the pair of its arm length and its leg length, listed down the diagonal. -/
def frobeniusCoordinates : List (ℕ × ℕ) :=
  (List.range μ.durfeeSize).map fun i ↦ (armLength μ (i, i), legLength μ (i, i))

/-- There is one pair of Frobenius coordinates for each diagonal cell. -/
@[simp]
theorem length_frobeniusCoordinates : μ.frobeniusCoordinates.length = μ.durfeeSize := by
  simp [frobeniusCoordinates]

/-- The `i`-th pair of Frobenius coordinates is the arm and leg length of the cell `(i, i)`. -/
@[simp]
theorem getElem_frobeniusCoordinates (i : ℕ) (h : i < μ.frobeniusCoordinates.length) :
    μ.frobeniusCoordinates[i] = (armLength μ (i, i), legLength μ (i, i)) := by
  simp [frobeniusCoordinates]

/-- A pair is a Frobenius coordinate exactly when it is the arm and leg length of a diagonal cell
of the diagram. -/
theorem mem_frobeniusCoordinates {p : ℕ × ℕ} :
    p ∈ μ.frobeniusCoordinates ↔
      ∃ i < μ.durfeeSize, (armLength μ (i, i), legLength μ (i, i)) = p := by
  simp [frobeniusCoordinates]

/-- **The arm coordinates are strictly decreasing.** -/
theorem sortedGT_map_fst_frobeniusCoordinates :
    (μ.frobeniusCoordinates.map Prod.fst).SortedGT :=
  List.sortedGT_iff_getElem_gt_getElem_of_lt.mpr fun i j hi _ hji ↦ by
    simpa using μ.armLength_diag_lt_armLength_diag hji (by simpa using hi)

/-- **The leg coordinates are strictly decreasing.** -/
theorem sortedGT_map_snd_frobeniusCoordinates :
    (μ.frobeniusCoordinates.map Prod.snd).SortedGT :=
  List.sortedGT_iff_getElem_gt_getElem_of_lt.mpr fun i j hi _ hji ↦ by
    simpa using μ.legLength_diag_lt_legLength_diag hji (by simpa using hi)

/-- **Transposition exchanges the arm and leg coordinates.** -/
@[simp]
theorem frobeniusCoordinates_transpose :
    μ.transpose.frobeniusCoordinates = μ.frobeniusCoordinates.map Prod.swap := by
  simp [frobeniusCoordinates, Function.comp_def, armLength_transpose, legLength_transpose]

/-- **The Frobenius coordinates determine the diagram.** -/
theorem frobeniusCoordinates_injective : Function.Injective frobeniusCoordinates := by
  intro μ ν h
  have hr : μ.durfeeSize = ν.durfeeSize := by
    rw [← length_frobeniusCoordinates, h, length_frobeniusCoordinates]
  have hc : ∀ i < μ.durfeeSize, armLength μ (i, i) = armLength ν (i, i) ∧
      legLength μ (i, i) = legLength ν (i, i) := fun i hi ↦ by
    have := List.getElem_of_eq h (by simpa using hi)
    simpa using this
  ext ⟨i, j⟩
  simp only [mem_cells]
  rcases le_total i j with hij | hij
  · rw [mk_mem_iff_of_le _ hij, mk_mem_iff_of_le _ hij, ← hr]
    exact and_congr_right fun hi ↦ by rw [(hc i hi).1]
  · rw [mk_mem_iff_of_ge _ hij, mk_mem_iff_of_ge _ hij, ← hr]
    exact and_congr_right fun hj ↦ by rw [(hc j hj).2]

end YoungDiagram

namespace TauCeti

open YoungDiagram

/-! ### Hook diagrams -/

/-- The **hook diagram** `(a | b)`: one row of `a + 1` cells and `b` further cells below the first
cell, in the first column. -/
def hookDiagram (a b : ℕ) : YoungDiagram where
  cells := {0} ×ˢ range (a + 1) ∪ Ioc 0 b ×ˢ {0}
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨hi, hj⟩ h
    simp only [coe_union, coe_product, coe_singleton, coe_range, coe_Ioc, Set.mem_union,
      Set.mem_prod, Set.mem_singleton_iff, Set.mem_Iio, Set.mem_Ioc] at h ⊢
    omega

/-- A cell lies in the hook `(a | b)` when it is in the first row, at most `a` cells to the right
of the corner, or in the first column, at most `b` cells below it. -/
@[simp]
theorem mem_hookDiagram {a b : ℕ} {c : ℕ × ℕ} :
    c ∈ hookDiagram a b ↔ c.1 = 0 ∧ c.2 ≤ a ∨ c.2 = 0 ∧ c.1 ≤ b := by
  obtain ⟨i, j⟩ := c
  rw [← mem_cells]
  simp only [hookDiagram, mem_union, mem_product, mem_singleton, mem_range, mem_Ioc]
  omega

/-- The row lengths of the hook `(a | b)`: `a + 1` in the first row, then `b` rows of length `1`. -/
theorem rowLen_hookDiagram (a b i : ℕ) :
    (hookDiagram a b).rowLen i = if i = 0 then a + 1 else if i ≤ b then 1 else 0 :=
  eq_of_forall_lt_iff fun j ↦ by
    rw [← mem_iff_lt_rowLen, mem_hookDiagram]
    split_ifs <;> omega


/-- The hook `(a | b)` has `a + b + 1` cells. -/
@[simp]
theorem card_hookDiagram (a b : ℕ) : (hookDiagram a b).card = a + b + 1 := by
  rw [YoungDiagram.card, hookDiagram, card_union_of_disjoint, card_product, card_product]
  · simp only [card_singleton, card_range, Nat.card_Ioc]
    omega
  · rw [disjoint_left]
    rintro ⟨i, j⟩ h h'
    simp only [mem_product, mem_singleton, mem_Ioc] at h h'
    omega

/-- The transpose of the hook `(a | b)` is the hook `(b | a)`. -/
@[simp]
theorem transpose_hookDiagram (a b : ℕ) : (hookDiagram a b).transpose = hookDiagram b a := by
  ext ⟨i, j⟩
  simp only [mem_cells, mem_transpose, mem_hookDiagram, Prod.fst_swap, Prod.snd_swap]
  omega

/-- The column lengths of the hook `(a | b)`: `b + 1` in the first column, then `a` columns of
length `1`. -/
theorem colLen_hookDiagram (a b j : ℕ) :
    (hookDiagram a b).colLen j = if j = 0 then b + 1 else if j ≤ a then 1 else 0 := by
  rw [← rowLen_transpose, transpose_hookDiagram, rowLen_hookDiagram]

/-- The first column of the hook `(a | b)` has `b + 1` cells. -/
theorem colLen_zero_hookDiagram (a b : ℕ) : (hookDiagram a b).colLen 0 = b + 1 := by
  simp [colLen_hookDiagram]

/-- The hook `(a | b)` has a single diagonal cell. -/
@[simp]
theorem durfeeSize_hookDiagram (a b : ℕ) : (hookDiagram a b).durfeeSize = 1 :=
  eq_of_forall_lt_iff fun i ↦ by
    rw [← mk_mem_iff_lt_durfeeSize, mem_hookDiagram]
    omega

/-- **The hook `(a | b)` has Frobenius coordinates `(a | b)`.** -/
@[simp]
theorem frobeniusCoordinates_hookDiagram (a b : ℕ) :
    (hookDiagram a b).frobeniusCoordinates = [(a, b)] := by
  simp [frobeniusCoordinates, armLength_def, legLength_def, rowLen_hookDiagram,
    colLen_zero_hookDiagram]

/-- The diagram of the partition `(1ⁿ⁺¹)` is the column `(0 | n)`. -/
theorem ofPartition_ones_succ (n : ℕ) :
    ofPartition (Nat.Partition.ones (n + 1)) = hookDiagram 0 n := by
  ext ⟨i, j⟩
  simp only [mem_cells, mem_iff_of_rowLen_le_one (rowLen_ofPartition_ones_le_one _ 0),
    colLen_zero_ofPartition, Nat.Partition.ones_parts, Multiset.card_replicate, mem_hookDiagram]
  omega

/-- The diagram of the partition `(n + 1)` is the row `(n | 0)`. -/
theorem ofPartition_indiscrete_succ (n : ℕ) :
    ofPartition (_root_.Nat.Partition.indiscrete (n + 1)) = hookDiagram n 0 := by
  ext ⟨i, j⟩
  simp only [mem_cells, mem_iff_of_colLen_le_one (colLen_ofPartition_indiscrete_le_one _),
    rowLen_zero_ofPartition, _root_.Nat.Partition.indiscrete_parts n.succ_ne_zero,
    Multiset.sup_singleton, mem_hookDiagram]
  omega

/-- A diagram whose first row has `a + 1` cells, whose next `b` rows have one cell each, and which
has no further rows is the hook `(a | b)`. -/
private theorem eq_hookDiagram_of_rowLen {μ : YoungDiagram} {a b : ℕ} (h₀ : μ.rowLen 0 = a + 1)
    (h₁ : ∀ i, 1 ≤ i → i ≤ b → μ.rowLen i = 1) (h₂ : ∀ i, b < i → μ.rowLen i = 0) :
    μ = hookDiagram a b := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_hookDiagram]
  split_ifs with hi hib
  · rwa [hi]
  · exact h₁ i (Nat.one_le_iff_ne_zero.mpr hi) hib
  · exact h₂ i (Nat.lt_of_not_le hib)

/-- **The diagrams interlaced by a column** are hooks: the skew shape `μ / (0 | b)` is a
horizontal strip exactly when `μ` is a hook `(a | b + 1)` or `(a | b)`, the first with a new cell
below the column and the second without. -/
theorem interlacedBy_hookDiagram_zero_iff {μ : YoungDiagram} {b : ℕ} :
    μ.InterlacedBy (hookDiagram 0 b) ↔ ∃ a, μ = hookDiagram a (b + 1) ∨ μ = hookDiagram a b := by
  simp only [interlacedBy_iff, rowLen_hookDiagram]
  constructor
  · intro h
    -- the row `i` of `μ` is squeezed between the rows `i` and `i - 1` of the column
    have hrow : ∀ i, 1 ≤ i → i ≤ b → μ.rowLen i = 1 := fun i hi hib ↦ by
      have h₁ := (h (i - 1)).1
      have h₂ := (h i).2
      rw [Nat.sub_add_cancel hi] at h₁
      split_ifs at h₁ h₂ <;> omega
    have hlow : ∀ i, b + 1 < i → μ.rowLen i = 0 := fun i hi ↦ by
      have h₁ := (h (i - 1)).1
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h₁
      split_ifs at h₁ <;> omega
    have h₀ := (h 0).2
    have hb := (h b).1
    simp only [↓reduceIte] at h₀
    have hb' : μ.rowLen (b + 1) ≤ 1 := by split_ifs at hb <;> omega
    have h₀' : μ.rowLen 0 = μ.rowLen 0 - 1 + 1 := by omega
    refine ⟨μ.rowLen 0 - 1, ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb' with hb₀ | hb₁
    · refine Or.inr (eq_hookDiagram_of_rowLen h₀' hrow fun i hi ↦ ?_)
      rcases (Nat.succ_le_of_lt hi).eq_or_lt with rfl | hi'
      · exact hb₀
      · exact hlow i hi'
    · refine Or.inl (eq_hookDiagram_of_rowLen h₀' (fun i hi hib ↦ ?_) hlow)
      rcases hib.eq_or_lt with rfl | hib'
      · exact hb₁
      · exact hrow i hi (Nat.le_of_lt_succ hib')
  · rintro ⟨a, rfl | rfl⟩ i <;>
    · simp only [rowLen_hookDiagram]
      split_ifs <;> first | contradiction | omega

end TauCeti
