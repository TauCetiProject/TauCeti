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

* `YoungDiagram.durfeeDissection`: the square and the two bounded diagrams.
* `YoungDiagram.durfeeDissection_area` and `YoungDiagram.durfeeDissection_rank`: transport
  of the area and rank along the equivalence.

The specialization to one square in Axiom Math's [rank generating series][HigherDyson]
is a statement reference. The cut and glue constructions here use Mathlib Young diagrams.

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
theorem durfeeSize_mem_diag_iff (μ : YoungDiagram) (i : ℕ) :
    (i, i) ∈ μ ↔ i < μ.durfeeSize := by
  unfold durfeeSize
  refine ⟨fun hi ↦ lt_of_not_ge fun h ↦ ?_, fun hi ↦ not_not.mp (Nat.find_min _ hi)⟩
  exact Nat.find_spec (exists_notMem_diag μ) (μ.up_left_mem h h hi)

private theorem mem_of_lt_durfeeSize {μ : YoungDiagram} {i j : ℕ}
    (hi : i < μ.durfeeSize) (hj : j < μ.durfeeSize) : (i, j) ∈ μ := by
  have hmax := (μ.durfeeSize_mem_diag_iff (max i j)).mpr (max_lt hi hj)
  exact μ.up_left_mem (le_max_left _ _) (le_max_right _ _) hmax

private theorem notMem_of_durfeeSize_le {μ : YoungDiagram} {i j : ℕ}
    (hi : μ.durfeeSize ≤ i) (hj : μ.durfeeSize ≤ j) : (i, j) ∉ μ := by
  intro hij
  exact (lt_irrefl _) ((μ.durfeeSize_mem_diag_iff _).mp (μ.up_left_mem hi hj hij))

private def rowShift (d : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  ⟨fun c ↦ (d + c.1, c.2), by
    rintro ⟨i, j⟩ ⟨k, l⟩ h
    simpa using h⟩

private def rightShift (d : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  (rowShift d).trans (Equiv.prodComm ℕ ℕ).toEmbedding

private def dropRowsCells (d : ℕ) (μ : YoungDiagram) : Finset (ℕ × ℕ) :=
  (μ.cells.filter fun c ↦ d ≤ c.1).image fun c ↦ (c.1 - d, c.2)

private theorem mem_dropRowsCells {d : ℕ} {μ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ dropRowsCells d μ ↔ (d + i, j) ∈ μ := by
  simp only [dropRowsCells, mem_image, mem_filter, mem_cells]
  constructor
  · rintro ⟨⟨k, l⟩, ⟨hc, hk⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rwa [Nat.add_sub_of_le hk]
  · intro hc
    exact ⟨(d + i, j), ⟨hc, Nat.le_add_right _ _⟩, by simp⟩

private def dropRows (d : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := dropRowsCells d μ
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨k, l⟩ ⟨hi, hj⟩ hc
    simp only [Finset.mem_coe, mem_dropRowsCells] at hc ⊢
    exact μ.up_left_mem (Nat.add_le_add_left hi d) hj hc

private theorem mem_dropRows {d : ℕ} {μ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ dropRows d μ ↔ (d + i, j) ∈ μ :=
  mem_dropRowsCells

private theorem dropRows_width_le {μ : YoungDiagram} {d : ℕ} (h : (d, d) ∉ μ) :
    (dropRows d μ).rowLen 0 ≤ d := by
  apply Nat.le_of_not_gt
  intro hd
  exact h (by simpa only [Nat.add_zero] using mem_dropRows.mp (mem_iff_lt_rowLen.mpr hd))

private theorem snd_lt_of_mem_of_width_le {μ : YoungDiagram} {d : ℕ}
    (hμ : μ.rowLen 0 ≤ d) {i j : ℕ} (h : (i, j) ∈ μ) : j < d :=
  (mem_iff_lt_rowLen.mp h).trans_le ((μ.rowLen_anti 0 i (Nat.zero_le _)).trans hμ)

private def glueCells (d : ℕ) (a b : YoungDiagram) : Finset (ℕ × ℕ) :=
  (rect d d).cells ∪ (a.cells.map (rightShift d) ∪ b.cells.map (rowShift d))

private theorem mem_glueCells {d : ℕ} {a b : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ glueCells d a b ↔
      (i < d ∧ j < d) ∨ (d ≤ j ∧ (j - d, i) ∈ a) ∨ (d ≤ i ∧ (i - d, j) ∈ b) := by
  simp only [glueCells, mem_union, mem_cells, mem_rect, mem_map]
  refine or_congr Iff.rfl (or_congr ?_ ?_)
  · constructor
    · rintro ⟨⟨k, l⟩, hkl, h⟩
      change (l, d + k) = (i, j) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨Nat.le_add_right _ _, by simpa only [Nat.add_sub_cancel_left] using hkl⟩
    · rintro ⟨hj, h⟩
      refine ⟨(j - d, i), h, ?_⟩
      change (i, d + (j - d)) = (i, j)
      rw [Nat.add_sub_of_le hj]
  · constructor
    · rintro ⟨⟨k, l⟩, hkl, h⟩
      change (d + k, l) = (i, j) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨Nat.le_add_right _ _, by simpa only [Nat.add_sub_cancel_left] using hkl⟩
    · rintro ⟨hi, h⟩
      refine ⟨(i - d, j), h, ?_⟩
      change (d + (i - d), j) = (i, j)
      rw [Nat.add_sub_of_le hi]

private theorem isLowerSet_glueCells {d : ℕ} {a b : YoungDiagram}
    (ha : a.rowLen 0 ≤ d) (hb : b.rowLen 0 ≤ d) : IsLowerSet (glueCells d a b : Set (ℕ × ℕ)) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ ⟨hi : k ≤ i, hj : l ≤ j⟩ hc
  simp only [Finset.mem_coe, mem_glueCells] at hc ⊢
  rcases hc with hSq | ⟨_, haMem⟩ | ⟨_, hbMem⟩
  · exact Or.inl ⟨hi.trans_lt hSq.1, hj.trans_lt hSq.2⟩
  · have hk := hi.trans_lt (snd_lt_of_mem_of_width_le ha haMem)
    by_cases hl : l < d
    · exact Or.inl ⟨hk, hl⟩
    · exact Or.inr (Or.inl ⟨Nat.le_of_not_gt hl,
        a.up_left_mem (Nat.sub_le_sub_right hj d) hi haMem⟩)
  · have hl := hj.trans_lt (snd_lt_of_mem_of_width_le hb hbMem)
    by_cases hk : k < d
    · exact Or.inl ⟨hk, hl⟩
    · exact Or.inr (Or.inr ⟨Nat.le_of_not_gt hk,
        b.up_left_mem (Nat.sub_le_sub_right hi d) hj hbMem⟩)

private def durfeeGlue (d : ℕ) (a b : YoungDiagram)
    (ha : a.rowLen 0 ≤ d) (hb : b.rowLen 0 ≤ d) : YoungDiagram :=
  ⟨glueCells d a b, isLowerSet_glueCells ha hb⟩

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
    · exact snd_lt_of_mem_of_width_le ha h
    · exact snd_lt_of_mem_of_width_le hb h
  exact eq_of_forall_lt_iff fun k ↦
    ((durfeeGlue d a b ha hb).durfeeSize_mem_diag_iff k).symm.trans (he k)

private theorem dropRows_durfeeGlue {d : ℕ} {a b : YoungDiagram}
    (ha : a.rowLen 0 ≤ d) (hb : b.rowLen 0 ≤ d) :
    dropRows d (durfeeGlue d a b ha hb) = b := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  rw [mem_dropRows, mem_durfeeGlue]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inr ⟨Nat.le_add_right _ _, by simpa using h⟩)⟩
  rcases h with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · omega
  · have := snd_lt_of_mem_of_width_le ha h
    omega
  · simpa using h

private theorem dropRows_transpose_durfeeGlue {d : ℕ} {a b : YoungDiagram}
    (ha : a.rowLen 0 ≤ d) (hb : b.rowLen 0 ≤ d) :
    dropRows d (durfeeGlue d a b ha hb).transpose = a := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  rw [mem_dropRows, mem_transpose]
  change (j, d + i) ∈ durfeeGlue d a b ha hb ↔ _
  rw [mem_durfeeGlue]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl ⟨Nat.le_add_right _ _, by simpa using h⟩)⟩
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · omega
  · simpa using h
  · have := snd_lt_of_mem_of_width_le hb h
    omega

private def durfeeSplit (μ : YoungDiagram) :
    Σ d : ℕ, {a : YoungDiagram // a.rowLen 0 ≤ d} × {b : YoungDiagram // b.rowLen 0 ≤ d} :=
  let d := μ.durfeeSize
  have h : (d, d) ∉ μ := notMem_of_durfeeSize_le le_rfl le_rfl
  have ht : (d, d) ∉ μ.transpose := by
    simpa only [mem_transpose, Prod.swap_prod_mk] using h
  ⟨d, ⟨⟨dropRows d μ.transpose, dropRows_width_le ht⟩,
    ⟨dropRows d μ, dropRows_width_le h⟩⟩⟩

private def durfeeJoin
    (p : Σ d : ℕ, {a : YoungDiagram // a.rowLen 0 ≤ d} × {b : YoungDiagram // b.rowLen 0 ≤ d}) :
    YoungDiagram :=
  durfeeGlue p.1 p.2.1.val p.2.2.val p.2.1.property p.2.2.property

private theorem durfeeJoin_split (μ : YoungDiagram) : durfeeJoin (durfeeSplit μ) = μ := by
  let d := μ.durfeeSize
  apply SetLike.ext
  rintro ⟨i, j⟩
  dsimp only [durfeeJoin, durfeeSplit]
  simp only [mem_durfeeGlue, mem_dropRows, mem_transpose, Prod.swap_prod_mk]
  constructor
  · rintro (⟨hi, hj⟩ | ⟨hj, h⟩ | ⟨hi, h⟩)
    · exact mem_of_lt_durfeeSize hi hj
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
      · exact (notMem_of_durfeeSize_le hi' (Nat.le_of_not_gt hj) h).elim

private theorem durfeeData_ext
    {p q : Σ d : ℕ, {a : YoungDiagram // a.rowLen 0 ≤ d} × {b : YoungDiagram // b.rowLen 0 ≤ d}}
    (hd : p.1 = q.1) (ha : p.2.1.val = q.2.1.val) (hb : p.2.2.val = q.2.2.val) :
    p = q := by
  rcases p with ⟨d, a, b⟩
  rcases q with ⟨e, a', b'⟩
  cases hd
  congr 1
  exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)

private theorem durfeeSplit_join
    (p : Σ d : ℕ, {a : YoungDiagram // a.rowLen 0 ≤ d} × {b : YoungDiagram // b.rowLen 0 ≤ d}) :
    durfeeSplit (durfeeJoin p) = p := by
  have hd : (durfeeJoin p).durfeeSize = p.1 := durfeeSize_glue _ _
  refine durfeeData_ext hd ?_ ?_
  · change dropRows (durfeeJoin p).durfeeSize (durfeeJoin p).transpose = p.2.1.val
    rw [hd]
    exact dropRows_transpose_durfeeGlue _ _
  · change dropRows (durfeeJoin p).durfeeSize (durfeeJoin p) = p.2.2.val
    rw [hd]
    exact dropRows_durfeeGlue _ _

/-- Cut a Young diagram into its Durfee square, the transposed diagram to its right, and
the diagram below it. Each of the latter two diagrams has first row of length at most the
side of the square. -/
def durfeeDissection :
    YoungDiagram ≃
      Σ d : ℕ, {a : YoungDiagram // a.rowLen 0 ≤ d} × {b : YoungDiagram // b.rowLen 0 ≤ d} where
  toFun := durfeeSplit
  invFun := durfeeJoin
  left_inv := durfeeJoin_split
  right_inv := durfeeSplit_join

/-- The first coordinate of the Durfee dissection is the side of the square. -/
theorem durfeeDissection_size (μ : YoungDiagram) : (durfeeDissection μ).1 = μ.durfeeSize := by
  unfold durfeeDissection durfeeSplit
  rfl

/-- A cell of the transposed right part corresponds to a cell to the right of the square. -/
theorem durfeeDissection_mem_right_iff (μ : YoungDiagram) (i j : ℕ) :
    (i, j) ∈ (durfeeDissection μ).2.1.val ↔ (j, μ.durfeeSize + i) ∈ μ := by
  change (i, j) ∈ dropRows μ.durfeeSize μ.transpose ↔ _
  rw [mem_dropRows, mem_transpose, Prod.swap_prod_mk]

/-- A cell of the lower part corresponds to a cell below the square. -/
theorem durfeeDissection_mem_below_iff (μ : YoungDiagram) (i j : ℕ) :
    (i, j) ∈ (durfeeDissection μ).2.2.val ↔ (μ.durfeeSize + i, j) ∈ μ := by
  change (i, j) ∈ dropRows μ.durfeeSize μ ↔ _
  exact mem_dropRows

/-- The cells of the reconstructed diagram are exactly the cells of the square and of
the two shifted pieces. -/
theorem durfeeDissection_symm_mem_iff
    (p : Σ d : ℕ, {a : YoungDiagram // a.rowLen 0 ≤ d} × {b : YoungDiagram // b.rowLen 0 ≤ d})
    (i j : ℕ) : (i, j) ∈ durfeeDissection.symm p ↔
      (i < p.1 ∧ j < p.1) ∨ (p.1 ≤ j ∧ (j - p.1, i) ∈ p.2.1.val) ∨
        (p.1 ≤ i ∧ (i - p.1, j) ∈ p.2.2.val) := by
  change (i, j) ∈
    durfeeGlue p.1 p.2.1.val p.2.2.val p.2.1.property p.2.2.property ↔ _
  exact mem_durfeeGlue

private theorem card_durfeeGlue {d : ℕ} {a b : YoungDiagram}
    (ha : a.rowLen 0 ≤ d) (hb : b.rowLen 0 ≤ d) :
    (durfeeGlue d a b ha hb).cells.card = d ^ 2 + a.cells.card + b.cells.card := by
  have h₁ : Disjoint (rect d d).cells (a.cells.map (rightShift d)) := by
    refine Finset.disjoint_left.mpr fun _ hSq hRight ↦ ?_
    obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_map.mp hRight
    have hlt : d + i < d := (mem_rect.mp ((mem_cells _).mp hSq)).2
    exact Nat.not_lt_of_ge (Nat.le_add_right _ _) hlt
  have h₂ : Disjoint (rect d d).cells (b.cells.map (rowShift d)) := by
    refine Finset.disjoint_left.mpr fun _ hSq hBelow ↦ ?_
    obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_map.mp hBelow
    have hlt : d + i < d := (mem_rect.mp ((mem_cells _).mp hSq)).1
    exact Nat.not_lt_of_ge (Nat.le_add_right _ _) hlt
  have h₃ : Disjoint (a.cells.map (rightShift d)) (b.cells.map (rowShift d)) := by
    refine Finset.disjoint_left.mpr fun _ hRight hBelow ↦ ?_
    obtain ⟨⟨i, j⟩, haMem, rfl⟩ := mem_map.mp hRight
    obtain ⟨⟨k, l⟩, _, he⟩ := mem_map.mp hBelow
    have hj : j < d := snd_lt_of_mem_of_width_le ha ((mem_cells _).mp haMem)
    have hEq : d + k = j := congrArg Prod.fst he
    omega
  change (glueCells d a b).card = _
  rw [glueCells, card_union_of_disjoint (disjoint_union_right.mpr ⟨h₁, h₂⟩),
    card_union_of_disjoint h₃, card_map, card_map, cells_rect, card_product, card_range,
    pow_two, Nat.add_assoc]

/-- The area of the original diagram is the area of its Durfee square plus the areas of
the two residual diagrams. -/
theorem durfeeDissection_area (μ : YoungDiagram) :
    μ.cells.card = (durfeeDissection μ).1 ^ 2 +
      (durfeeDissection μ).2.1.val.cells.card + (durfeeDissection μ).2.2.val.cells.card := by
  let p := durfeeDissection μ
  have h := durfeeDissection.symm_apply_apply μ
  change durfeeGlue p.1 p.2.1.val p.2.2.val p.2.1.property p.2.2.property = μ at h
  change μ.cells.card = p.1 ^ 2 + p.2.1.val.cells.card + p.2.2.val.cells.card
  rw [← h]
  exact card_durfeeGlue _ _

private theorem durfeeGlue_transpose {d : ℕ} {a b : YoungDiagram}
    (ha : a.rowLen 0 ≤ d) (hb : b.rowLen 0 ≤ d) :
    (durfeeGlue d a b ha hb).transpose = durfeeGlue d b a hb ha := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  simp only [mem_transpose, Prod.swap_prod_mk, mem_durfeeGlue]
  tauto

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
    · have hlt := snd_lt_of_mem_of_width_le hb hbMem
      omega
  · intro hj
    by_cases hjD : j < d
    · exact Or.inl ⟨by omega, hjD⟩
    · exact Or.inr (Or.inl ⟨by omega, mem_iff_lt_colLen.mpr (by omega)⟩)

private theorem colLen_zero_durfeeGlue {d : ℕ} {a b : YoungDiagram}
    (ha : a.rowLen 0 ≤ d) (hb : b.rowLen 0 ≤ d) :
    (durfeeGlue d a b ha hb).colLen 0 = d + b.colLen 0 := by
  rw [← rowLen_transpose, durfeeGlue_transpose, rowLen_zero_durfeeGlue]

/-- The rank, the first row length minus the first column length, is the difference of the
first column lengths of the transposed right part and the lower part. -/
theorem durfeeDissection_rank (μ : YoungDiagram) :
    (μ.rowLen 0 : ℤ) - μ.colLen 0 =
      ((durfeeDissection μ).2.1.val.colLen 0 : ℤ) - (durfeeDissection μ).2.2.val.colLen 0 := by
  let p := durfeeDissection μ
  have h := durfeeDissection.symm_apply_apply μ
  change durfeeGlue p.1 p.2.1.val p.2.2.val p.2.1.property p.2.2.property = μ at h
  change (μ.rowLen 0 : ℤ) - μ.colLen 0 = (p.2.1.val.colLen 0 : ℤ) - p.2.2.val.colLen 0
  rw [← h, rowLen_zero_durfeeGlue, colLen_zero_durfeeGlue]
  push_cast
  omega

end YoungDiagram
