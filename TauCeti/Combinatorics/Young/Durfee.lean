/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Diagram
import Mathlib.Data.Nat.Find
import TauCeti.Combinatorics.Young.Rect.Basic

/-!
# Durfee-square dissection of a Young diagram

A Young diagram splits into its Durfee square, the transpose of the part to the right,
and the part below. Each residual diagram has first row of length at most the side
of the square. Gluing these pieces gives an equivalence with pairs of bounded diagrams.
The equivalence computes both the area and the difference of the first row and column lengths.

## Main results

* `YoungDiagram.durfeeSize_eq_card_filter_fst_eq_snd`,
  `YoungDiagram.durfeeSize_eq_card_lt_rowLen`: the Durfee size is the number of diagonal cells,
  and the number of rows `i` of length greater than `i`.
* `YoungDiagram.durfeeSize_sq_le_card`: the Durfee square fits in the diagram, so its side is at
  most the number of cells (`YoungDiagram.durfeeSize_le_card`).
* `YoungDiagram.durfeeDissection`: the square and the two bounded diagrams.
* `YoungDiagram.card_cells_eq_durfeeDissection` and
  `YoungDiagram.rowLen_zero_sub_colLen_zero_eq_durfeeDissection`: transport of the area and rank
  along the equivalence.
* `YoungDiagram.card_durfeeDissection_symm`: the area of the diagram glued from a square and two
  residual diagrams.
* `YoungDiagram.transpose_durfeeDissection_symm` and `YoungDiagram.durfeeDissection_transpose`:
  transposing a diagram swaps its two residual diagrams.
* `YoungDiagram.durfeeDissection_right_eq_below` and
  `YoungDiagram.card_eq_durfeeSize_sq_add_two_mul`: for a symmetric diagram, the transposed right
  part is the lower part `ν`, and the area is `d² + 2|ν|`.

The dissection used here is the one in [Garvan, *New combinatorial interpretations of
Ramanujan's partition congruences mod 5, 7 and 11*][Garvan1988], §7, pp. 66–67.
The specialization to one square in Axiom Math's [rank generating series][HigherDyson]
is a statement reference. The cut and glue constructions here use Mathlib Young diagrams.

[Garvan1988]: https://doi.org/10.1090/S0002-9947-1988-0920146-8
[HigherDyson]: https://github.com/AxiomMath/HigherDyson3/blob/1ac34d8d93279abed3204f7a63e87d8236599346/HigherDyson3/Dyson/CombinatorialGenSeries.lean#L33-L66
-/

public section

open Finset

namespace YoungDiagram

private theorem exists_notMem_diag (μ : YoungDiagram) : ∃ d : ℕ, (d, d) ∉ μ :=
  ⟨μ.rowLen 0, fun h ↦ not_lt_of_ge (μ.rowLen_anti 0 (μ.rowLen 0) (Nat.zero_le _))
    (mem_iff_lt_rowLen.mp h)⟩

/-- The side of the largest square in the top left of the diagram. -/
def durfeeSize (μ : YoungDiagram) : ℕ :=
  Nat.find (exists_notMem_diag μ)

/-- A diagonal cell is in the diagram exactly when its index is smaller than the Durfee size. -/
@[simp]
theorem mk_mem_iff_lt_durfeeSize (μ : YoungDiagram) (i : ℕ) :
    (i, i) ∈ μ ↔ i < μ.durfeeSize := by
  unfold durfeeSize
  refine ⟨fun hi ↦ lt_of_not_ge fun h ↦ ?_, fun hi ↦ not_not.mp (Nat.find_min _ hi)⟩
  exact Nat.find_spec (exists_notMem_diag μ) (μ.up_left_mem h h hi)

/-- Every cell in the Durfee square belongs to the diagram. -/
theorem mk_mem_of_lt_durfeeSize {μ : YoungDiagram} {i j : ℕ}
    (hi : i < μ.durfeeSize) (hj : j < μ.durfeeSize) : (i, j) ∈ μ := by
  have hmax := (μ.mk_mem_iff_lt_durfeeSize (max i j)).mpr (max_lt hi hj)
  exact μ.up_left_mem (le_max_left _ _) (le_max_right _ _) hmax

/-- A cell weakly southeast of the first missing diagonal cell is outside the diagram. -/
theorem mk_notMem_of_durfeeSize_le {μ : YoungDiagram} {i j : ℕ}
    (hi : μ.durfeeSize ≤ i) (hj : μ.durfeeSize ≤ j) : (i, j) ∉ μ := by
  intro hij
  exact (lt_irrefl _) ((μ.mk_mem_iff_lt_durfeeSize _).mp (μ.up_left_mem hi hj hij))

/-- Transposition preserves the Durfee size, since it fixes every diagonal cell. -/
@[simp]
theorem durfeeSize_transpose (μ : YoungDiagram) : μ.transpose.durfeeSize = μ.durfeeSize :=
  eq_of_forall_lt_iff fun i ↦ by
    rw [← mk_mem_iff_lt_durfeeSize, ← mk_mem_iff_lt_durfeeSize, mem_transpose, Prod.swap_prod_mk]

/-- The Durfee size of `μ` is the number of its diagonal cells. -/
theorem durfeeSize_eq_card_filter_fst_eq_snd (μ : YoungDiagram) :
    μ.durfeeSize = #{c ∈ μ.cells | c.1 = c.2} := by
  have h : {c ∈ μ.cells | c.1 = c.2} = (range μ.durfeeSize).image fun i => (i, i) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_cells, mem_image, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨hc, rfl⟩
      exact ⟨i, (mk_mem_iff_lt_durfeeSize μ i).1 hc, rfl, rfl⟩
    · rintro ⟨k, hk, rfl, rfl⟩
      exact ⟨(mk_mem_iff_lt_durfeeSize μ k).2 hk, rfl⟩
  rw [h, card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1, card_range]

/-- The Durfee size of `μ` is the number of rows `i < colLen 0` (counted from `0`) of length
greater than `i`. -/
theorem durfeeSize_eq_card_lt_rowLen (μ : YoungDiagram) :
    μ.durfeeSize = #{i ∈ range (μ.colLen 0) | i < μ.rowLen i} := by
  have h : {i ∈ range (μ.colLen 0) | i < μ.rowLen i} = range μ.durfeeSize := by
    ext i
    simp only [mem_filter, mem_range, ← mem_iff_lt_rowLen, ← mem_iff_lt_colLen,
      mk_mem_iff_lt_durfeeSize]
    exact ⟨And.right, fun hi => ⟨mk_mem_of_lt_durfeeSize hi (Nat.zero_lt_of_lt hi), hi⟩⟩
  rw [h, card_range]

/-- The Durfee square fits in the diagram: `durfeeSize μ ^ 2 ≤ |μ|`. -/
theorem durfeeSize_sq_le_card (μ : YoungDiagram) : μ.durfeeSize ^ 2 ≤ μ.card := by
  have h : range μ.durfeeSize ×ˢ range μ.durfeeSize ⊆ μ.cells := fun c hc => by
    rw [mem_product, mem_range, mem_range] at hc
    exact mk_mem_of_lt_durfeeSize hc.1 hc.2
  simpa [sq] using card_le_card h

/-- The side of the Durfee square is at most the number of cells. -/
theorem durfeeSize_le_card (μ : YoungDiagram) : μ.durfeeSize ≤ μ.card :=
  (Nat.le_self_pow two_ne_zero _).trans μ.durfeeSize_sq_le_card

private def rowShift (d : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  ⟨fun c ↦ (d + c.1, c.2), by
    rintro ⟨i, j⟩ ⟨k, l⟩ h
    simpa using h⟩

private def rightShift (d : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  (rowShift d).trans (Equiv.prodComm ℕ ℕ).toEmbedding

private theorem rowShift_apply (d : ℕ) (c : ℕ × ℕ) :
    rowShift d c = (d + c.1, c.2) := rfl

private theorem mem_map_rowShift {s : Finset (ℕ × ℕ)} {d i j : ℕ} :
    (i, j) ∈ s.map (rowShift d) ↔ d ≤ i ∧ (i - d, j) ∈ s := by
  rw [mem_map]
  constructor
  · rintro ⟨⟨k, l⟩, hkl, h⟩
    rw [rowShift_apply] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨Nat.le_add_right _ _, by simpa only [Nat.add_sub_cancel_left] using hkl⟩
  · rintro ⟨hi, h⟩
    exact ⟨(i - d, j), h, by simp only [rowShift_apply, Nat.add_sub_of_le hi]⟩

private theorem mem_map_rightShift {s : Finset (ℕ × ℕ)} {d i j : ℕ} :
    (i, j) ∈ s.map (rightShift d) ↔ d ≤ j ∧ (j - d, i) ∈ s := by
  rw [rightShift, ← map_map, mem_map_equiv]
  exact mem_map_rowShift

private def durfeeTail (μ : YoungDiagram) (d : ℕ) (h : (d, d) ∉ μ) :
    {a : YoungDiagram // a.rowLen 0 ≤ d} :=
  ⟨μ.dropRows d, by
    rw [rowLen_dropRows, Nat.add_zero]
    exact le_of_not_gt fun hd ↦ h (mem_iff_lt_rowLen.mpr hd)⟩

private def glueCells (d : ℕ) (a b : YoungDiagram) : Finset (ℕ × ℕ) :=
  (rect d d).cells ∪ (a.cells.map (rightShift d) ∪ b.cells.map (rowShift d))

private theorem mem_glueCells {d : ℕ} {a b : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ glueCells d a b ↔
      (i < d ∧ j < d) ∨ (d ≤ j ∧ (j - d, i) ∈ a) ∨ (d ≤ i ∧ (i - d, j) ∈ b) := by
  simp only [glueCells, mem_union, mem_map_rightShift, mem_map_rowShift, mem_cells, mem_rect]

private theorem isLowerSet_glueCells {d : ℕ} {a b : YoungDiagram}
    (ha : a.rowLen 0 ≤ d) (hb : b.rowLen 0 ≤ d) : IsLowerSet (glueCells d a b : Set (ℕ × ℕ)) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ ⟨hi : k ≤ i, hj : l ≤ j⟩ hc
  simp only [Finset.mem_coe, mem_glueCells] at hc ⊢
  rcases hc with hSq | ⟨_, haMem⟩ | ⟨_, hbMem⟩
  · exact Or.inl ⟨hi.trans_lt hSq.1, hj.trans_lt hSq.2⟩
  · have hk := hi.trans_lt (snd_lt_of_rowLen_zero_le_of_mem ha haMem)
    by_cases hl : l < d
    · exact Or.inl ⟨hk, hl⟩
    · exact Or.inr (Or.inl ⟨Nat.le_of_not_gt hl,
        a.up_left_mem (Nat.sub_le_sub_right hj d) hi haMem⟩)
  · have hl := hj.trans_lt (snd_lt_of_rowLen_zero_le_of_mem hb hbMem)
    by_cases hk : k < d
    · exact Or.inl ⟨hk, hl⟩
    · exact Or.inr (Or.inr ⟨Nat.le_of_not_gt hk,
        b.up_left_mem (Nat.sub_le_sub_right hi d) hj hbMem⟩)

private def durfeeGlue (d : ℕ) (a b : YoungDiagram)
    (ha : a.rowLen 0 ≤ d) (hb : b.rowLen 0 ≤ d) : YoungDiagram :=
  ⟨glueCells d a b, isLowerSet_glueCells ha hb⟩

private theorem cells_durfeeGlue {d : ℕ} {a b : YoungDiagram} {ha hb} :
    (durfeeGlue d a b ha hb).cells = glueCells d a b := rfl

private theorem mem_durfeeGlue {d : ℕ} {a b : YoungDiagram} {ha hb} {i j : ℕ} :
    (i, j) ∈ durfeeGlue d a b ha hb ↔
      (i < d ∧ j < d) ∨ (d ≤ j ∧ (j - d, i) ∈ a) ∨ (d ≤ i ∧ (i - d, j) ∈ b) :=
  mem_glueCells

private theorem durfeeSize_glue {d : ℕ} {a b : YoungDiagram}
    (ha : a.rowLen 0 ≤ d) (hb : b.rowLen 0 ≤ d) :
    (durfeeGlue d a b ha hb).durfeeSize = d := by
  have he (k : ℕ) : (k, k) ∈ durfeeGlue d a b ha hb ↔ k < d := by
    rw [mem_durfeeGlue]
    refine ⟨fun h ↦ ?_, fun hk ↦ Or.inl ⟨hk, hk⟩⟩
    rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact h.1
    · exact snd_lt_of_rowLen_zero_le_of_mem ha h
    · exact snd_lt_of_rowLen_zero_le_of_mem hb h
  exact eq_of_forall_lt_iff fun k ↦
    ((durfeeGlue d a b ha hb).mk_mem_iff_lt_durfeeSize k).symm.trans (he k)

private theorem add_mem_durfeeGlue_iff {d : ℕ} {a b : YoungDiagram}
    (ha : a.rowLen 0 ≤ d) (hb : b.rowLen 0 ≤ d) {i j : ℕ} :
    (d + i, j) ∈ durfeeGlue d a b ha hb ↔ (i, j) ∈ b := by
  rw [mem_durfeeGlue]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inr ⟨Nat.le_add_right _ _, by simpa using h⟩)⟩
  rcases h with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · omega
  · have := snd_lt_of_rowLen_zero_le_of_mem ha h
    omega
  · simpa using h

private theorem mem_add_durfeeGlue_iff {d : ℕ} {a b : YoungDiagram}
    (ha : a.rowLen 0 ≤ d) (hb : b.rowLen 0 ≤ d) {i j : ℕ} :
    (j, d + i) ∈ durfeeGlue d a b ha hb ↔ (i, j) ∈ a := by
  rw [mem_durfeeGlue]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl ⟨Nat.le_add_right _ _, by simpa using h⟩)⟩
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · omega
  · simpa using h
  · have := snd_lt_of_rowLen_zero_le_of_mem hb h
    omega

/-- A square size together with two diagrams whose row lengths are bounded by that size. -/
abbrev DurfeeDiagramData :=
  Σ d : ℕ, {a : YoungDiagram // a.rowLen 0 ≤ d} × {b : YoungDiagram // b.rowLen 0 ≤ d}

private def durfeeSplit (μ : YoungDiagram) : DurfeeDiagramData :=
  let d := μ.durfeeSize
  have h : (d, d) ∉ μ := mk_notMem_of_durfeeSize_le le_rfl le_rfl
  have ht : (d, d) ∉ μ.transpose := by
    simpa only [mem_transpose, Prod.swap_prod_mk] using h
  ⟨d, durfeeTail μ.transpose d ht, durfeeTail μ d h⟩

private theorem durfeeSplit_fst (μ : YoungDiagram) :
    (durfeeSplit μ).1 = μ.durfeeSize := rfl

private theorem durfeeSplit_mem_right_iff (μ : YoungDiagram) (i j : ℕ) :
    (i, j) ∈ (durfeeSplit μ).2.1.val ↔ (j, μ.durfeeSize + i) ∈ μ := by
  simp only [durfeeSplit, durfeeTail, mem_dropRows, mem_transpose, Prod.swap_prod_mk]

private theorem durfeeSplit_mem_below_iff (μ : YoungDiagram) (i j : ℕ) :
    (i, j) ∈ (durfeeSplit μ).2.2.val ↔ (μ.durfeeSize + i, j) ∈ μ := by
  simp only [durfeeSplit, durfeeTail, mem_dropRows]

private def durfeeJoin (p : DurfeeDiagramData) : YoungDiagram :=
  durfeeGlue p.1 p.2.1.val p.2.2.val p.2.1.property p.2.2.property

private theorem durfeeJoin_split (μ : YoungDiagram) : durfeeJoin (durfeeSplit μ) = μ := by
  let d := μ.durfeeSize
  apply SetLike.ext
  rintro ⟨i, j⟩
  simp only [durfeeJoin, mem_durfeeGlue, durfeeSplit_fst,
    durfeeSplit_mem_right_iff, durfeeSplit_mem_below_iff]
  constructor
  · rintro (⟨hi, hj⟩ | ⟨hj, h⟩ | ⟨hi, h⟩)
    · exact mk_mem_of_lt_durfeeSize hi hj
    · rwa [Nat.add_sub_of_le hj] at h
    · rwa [Nat.add_sub_of_le hi] at h
  · intro h
    by_cases hi : i < d
    · by_cases hj : j < d
      · exact Or.inl ⟨hi, hj⟩
      · have hj' : d ≤ j := Nat.le_of_not_gt hj
        exact Or.inr (Or.inl ⟨hj', by rwa [Nat.add_sub_of_le hj']⟩)
    · have hi' : d ≤ i := Nat.le_of_not_gt hi
      by_cases hj : j < d
      · exact Or.inr (Or.inr ⟨hi', by rwa [Nat.add_sub_of_le hi']⟩)
      · exact (mk_notMem_of_durfeeSize_le hi' (Nat.le_of_not_gt hj) h).elim

private theorem durfeeData_ext {p q : DurfeeDiagramData}
    (hd : p.1 = q.1) (ha : p.2.1.val = q.2.1.val) (hb : p.2.2.val = q.2.2.val) :
    p = q := by
  rcases p with ⟨d, a, b⟩
  rcases q with ⟨e, a', b'⟩
  cases hd
  congr 1
  exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)

private theorem durfeeSplit_join (p : DurfeeDiagramData) :
    durfeeSplit (durfeeJoin p) = p := by
  have hd : (durfeeJoin p).durfeeSize = p.1 := durfeeSize_glue _ _
  refine durfeeData_ext ((durfeeSplit_fst _).trans hd) ?_ ?_
  · exact SetLike.ext fun ⟨i, j⟩ ↦ by
      rw [durfeeSplit_mem_right_iff, hd, durfeeJoin, mem_add_durfeeGlue_iff]
  · exact SetLike.ext fun ⟨i, j⟩ ↦ by
      rw [durfeeSplit_mem_below_iff, hd, durfeeJoin, add_mem_durfeeGlue_iff]

/-- Cut a Young diagram into its Durfee square, the transposed diagram to its right, and
the diagram below it. Each of the latter two diagrams has first row of length at most the
side of the square. -/
def durfeeDissection : YoungDiagram ≃ DurfeeDiagramData where
  toFun := durfeeSplit
  invFun := durfeeJoin
  left_inv := durfeeJoin_split
  right_inv := durfeeSplit_join

private theorem durfeeDissection_apply (μ : YoungDiagram) :
    durfeeDissection μ = durfeeSplit μ := rfl

private theorem durfeeDissection_symm_apply (p : DurfeeDiagramData) :
    durfeeDissection.symm p = durfeeGlue p.1 p.2.1.val p.2.2.val p.2.1.property p.2.2.property :=
  rfl

/-- The first coordinate of the Durfee dissection is the side of the square. -/
@[simp]
theorem durfeeDissection_fst (μ : YoungDiagram) : (durfeeDissection μ).1 = μ.durfeeSize := by
  rw [durfeeDissection_apply, durfeeSplit_fst]

/-- The Durfee size of the reconstructed diagram is the supplied square size. -/
@[simp]
theorem durfeeSize_durfeeDissection_symm (p : DurfeeDiagramData) :
    (durfeeDissection.symm p).durfeeSize = p.1 := by
  rw [durfeeDissection_symm_apply, durfeeSize_glue]

/-- A cell of the transposed right part corresponds to a cell to the right of the square. -/
@[simp]
theorem mem_durfeeDissection_right_iff (μ : YoungDiagram) (i j : ℕ) :
    (i, j) ∈ (durfeeDissection μ).2.1.val ↔ (j, μ.durfeeSize + i) ∈ μ := by
  rw [durfeeDissection_apply, durfeeSplit_mem_right_iff]

/-- A cell of the lower part corresponds to a cell below the square. -/
@[simp]
theorem mem_durfeeDissection_below_iff (μ : YoungDiagram) (i j : ℕ) :
    (i, j) ∈ (durfeeDissection μ).2.2.val ↔ (μ.durfeeSize + i, j) ∈ μ := by
  rw [durfeeDissection_apply, durfeeSplit_mem_below_iff]

/-- The cells of the reconstructed diagram are exactly the cells of the square and of
the two shifted pieces. -/
@[simp]
theorem mem_durfeeDissection_symm (p : DurfeeDiagramData) (i j : ℕ) :
    (i, j) ∈ durfeeDissection.symm p ↔
      (i < p.1 ∧ j < p.1) ∨ (p.1 ≤ j ∧ (j - p.1, i) ∈ p.2.1.val) ∨
        (p.1 ≤ i ∧ (i - p.1, j) ∈ p.2.2.val) := by
  rw [durfeeDissection_symm_apply, mem_durfeeGlue]

private theorem card_durfeeGlue {d : ℕ} {a b : YoungDiagram}
    (ha : a.rowLen 0 ≤ d) (hb : b.rowLen 0 ≤ d) :
    (durfeeGlue d a b ha hb).cells.card = d ^ 2 + a.cells.card + b.cells.card := by
  have h₁ : Disjoint (rect d d).cells (a.cells.map (rightShift d)) := by
    refine Finset.disjoint_left.mpr fun ⟨i, j⟩ hSq hRight ↦ ?_
    exact (not_lt_of_ge (mem_map_rightShift.mp hRight).1) (mem_rect.mp ((mem_cells _).mp hSq)).2
  have h₂ : Disjoint (rect d d).cells (b.cells.map (rowShift d)) := by
    refine Finset.disjoint_left.mpr fun ⟨i, j⟩ hSq hBelow ↦ ?_
    exact (not_lt_of_ge (mem_map_rowShift.mp hBelow).1) (mem_rect.mp ((mem_cells _).mp hSq)).1
  have h₃ : Disjoint (a.cells.map (rightShift d)) (b.cells.map (rowShift d)) := by
    refine Finset.disjoint_left.mpr fun ⟨i, j⟩ hRight hBelow ↦ ?_
    have haMem := (mem_cells _).mp (mem_map_rightShift.mp hRight).2
    have hi : i < d := snd_lt_of_rowLen_zero_le_of_mem ha haMem
    exact (not_lt_of_ge (mem_map_rowShift.mp hBelow).1) hi
  rw [cells_durfeeGlue, glueCells, card_union_of_disjoint (disjoint_union_right.mpr ⟨h₁, h₂⟩),
    card_union_of_disjoint h₃, card_map, card_map, cells_rect, card_product, card_range,
    pow_two, Nat.add_assoc]

/-- The area of the original diagram is the area of its Durfee square plus the areas of
the two residual diagrams. -/
theorem card_cells_eq_durfeeDissection (μ : YoungDiagram) :
    μ.cells.card = (durfeeDissection μ).1 ^ 2 +
      (durfeeDissection μ).2.1.val.cells.card + (durfeeDissection μ).2.2.val.cells.card := by
  conv_lhs => rw [← durfeeDissection.symm_apply_apply μ, durfeeDissection_symm_apply]
  exact card_durfeeGlue _ _

/-- The area of the reconstructed diagram is the area of the square plus the areas of the two
supplied residual diagrams. -/
@[simp]
theorem card_durfeeDissection_symm (p : DurfeeDiagramData) :
    (durfeeDissection.symm p).card = p.1 ^ 2 + p.2.1.val.card + p.2.2.val.card := by
  rw [YoungDiagram.card, card_cells_eq_durfeeDissection, Equiv.apply_symm_apply]

private theorem durfeeGlue_transpose {d : ℕ} {a b : YoungDiagram}
    (ha : a.rowLen 0 ≤ d) (hb : b.rowLen 0 ≤ d) :
    (durfeeGlue d a b ha hb).transpose = durfeeGlue d b a hb ha := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  simp only [mem_transpose, Prod.swap_prod_mk, mem_durfeeGlue]
  tauto

/-- Transposing the reconstructed diagram swaps the two supplied residual diagrams. -/
@[simp]
theorem transpose_durfeeDissection_symm (p : DurfeeDiagramData) :
    (durfeeDissection.symm p).transpose = durfeeDissection.symm ⟨p.1, p.2.2, p.2.1⟩ := by
  rw [durfeeDissection_symm_apply, durfeeDissection_symm_apply, durfeeGlue_transpose]

/-- Transposing a diagram keeps the side of its Durfee square and swaps its two residual
diagrams. -/
@[simp]
theorem durfeeDissection_transpose (μ : YoungDiagram) :
    durfeeDissection μ.transpose =
      ⟨(durfeeDissection μ).1, (durfeeDissection μ).2.2, (durfeeDissection μ).2.1⟩ := by
  rw [← Equiv.eq_symm_apply, ← transpose_durfeeDissection_symm, Equiv.symm_apply_apply]

/-- The part of a symmetric diagram to the right of its Durfee square, transposed, is the part
below the square. -/
theorem durfeeDissection_right_eq_below {μ : YoungDiagram} (hμ : μ.transpose = μ) :
    (durfeeDissection μ).2.1.val = (durfeeDissection μ).2.2.val := by
  have h := congrArg (fun p : DurfeeDiagramData ↦ p.2.1.val) (durfeeDissection_transpose μ)
  rwa [hμ] at h

/-- A symmetric diagram has `d² + 2|ν|` cells, where `d` is the side of its Durfee square and `ν`
the part below the square. -/
theorem card_eq_durfeeSize_sq_add_two_mul {μ : YoungDiagram} (hμ : μ.transpose = μ) :
    μ.card = μ.durfeeSize ^ 2 + 2 * (durfeeDissection μ).2.2.val.card := by
  rw [YoungDiagram.card, card_cells_eq_durfeeDissection, durfeeDissection_right_eq_below hμ,
    ← durfeeDissection_fst μ]
  ring

private theorem rowLen_zero_durfeeGlue {d : ℕ} {a b : YoungDiagram}
    (ha : a.rowLen 0 ≤ d) (hb : b.rowLen 0 ≤ d) :
    (durfeeGlue d a b ha hb).rowLen 0 = d + a.colLen 0 := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← mem_iff_lt_rowLen, mem_durfeeGlue]
  constructor
  · rintro (⟨_, hj⟩ | ⟨hj, haMem⟩ | ⟨h0, hbMem⟩)
    · exact hj.trans_le (Nat.le_add_right _ _)
    · have hlt := mem_iff_lt_colLen.mp haMem
      omega
    · have hlt := snd_lt_of_rowLen_zero_le_of_mem hb hbMem
      omega
  · intro hj
    by_cases hjD : j < d
    · exact Or.inl ⟨by omega, hjD⟩
    · exact Or.inr (Or.inl ⟨by omega, mem_iff_lt_colLen.mpr (by omega)⟩)

private theorem colLen_zero_durfeeGlue {d : ℕ} {a b : YoungDiagram}
    (ha : a.rowLen 0 ≤ d) (hb : b.rowLen 0 ≤ d) :
    (durfeeGlue d a b ha hb).colLen 0 = d + b.colLen 0 := by
  rw [← rowLen_transpose, durfeeGlue_transpose, rowLen_zero_durfeeGlue]

/-- The first row extends past the square by one cell per row of the transposed right part. -/
theorem rowLen_zero_eq_durfeeSize_add (μ : YoungDiagram) :
    μ.rowLen 0 = μ.durfeeSize + (durfeeDissection μ).2.1.val.colLen 0 := by
  conv_lhs => rw [← durfeeDissection.symm_apply_apply μ, durfeeDissection_symm_apply]
  rw [rowLen_zero_durfeeGlue]
  exact congrArg (· + _) (durfeeDissection_fst μ)

/-- The first column extends past the square by one cell per row of the lower part. -/
theorem colLen_zero_eq_durfeeSize_add (μ : YoungDiagram) :
    μ.colLen 0 = μ.durfeeSize + (durfeeDissection μ).2.2.val.colLen 0 := by
  conv_lhs => rw [← durfeeDissection.symm_apply_apply μ, durfeeDissection_symm_apply]
  rw [colLen_zero_durfeeGlue]
  exact congrArg (· + _) (durfeeDissection_fst μ)

/-- The rank, the first row length minus the first column length, is the difference of the
first column lengths of the transposed right part and the lower part. -/
theorem rowLen_zero_sub_colLen_zero_eq_durfeeDissection (μ : YoungDiagram) :
    (μ.rowLen 0 : ℤ) - μ.colLen 0 =
      ((durfeeDissection μ).2.1.val.colLen 0 : ℤ) - (durfeeDissection μ).2.2.val.colLen 0 := by
  rw [rowLen_zero_eq_durfeeSize_add μ, colLen_zero_eq_durfeeSize_add μ]
  push_cast
  omega

end YoungDiagram
