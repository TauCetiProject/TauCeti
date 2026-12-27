/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.Combinatorics.Young.VerticalStrip
public import TauCeti.Order.Hom.Basic
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Rectangular Young diagrams and column chains of semistandard tableaux

The rectangular Young diagram `YoungDiagram.rect d m` has `d` rows and `m` columns, so its cells are
the pairs `(i, j)` with `i < d` and `j < m`. Reading a bounded semistandard Young tableau of shape
`YoungDiagram.rect d m` with entries in `{0, …, n - 1}` column by column identifies each column with
a strictly increasing map `Fin d ↪o Fin n`, and weak increase along rows becomes monotonicity across
columns with respect to the componentwise order on `Fin d ↪o Fin n`.

The cell `(i, j)` of `YoungDiagram.rect d m` has hook length `(d - 1 - i) + (m - 1 - j) + 1`, so the
half turn of the rectangle carries it to a cell of hook length `i + j + 1`.

## Main definitions

* `YoungDiagram.rect d m`: the `d × m` rectangular Young diagram.
* `TauCeti.BoundedSSYT.rectColsEquiv n d m`: the equivalence
  `(Fin m →o (Fin d ↪o Fin n)) ≃ TauCeti.BoundedSSYT n (YoungDiagram.rect d m)` between monotone
  chains of `m` column embeddings and bounded rectangular semistandard tableaux.

## Main results

* `YoungDiagram.hookLength_rect`: the hook lengths of a rectangle.
* `YoungDiagram.prod_hookLength_rect`: the product of the values of any function at the hook
  lengths of `rect d m` is `∏_(i < d) ∏_(j < m) f (i + j + 1)`.
* `YoungDiagram.prod_cells_rect_apply_add_sub`: the product of the values of any function at the
  shifted contents `d + k + j - i` of the cells `(i, j)` of `rect d m` is
  `∏_(i < d) ∏_(j < m) f (i + j + k + 1)`.
-/

public section

namespace YoungDiagram

/-- The rectangular Young diagram with `d` rows and `m` columns, whose cells are
`{0, …, d - 1} × {0, …, m - 1}`. -/
def rect (d m : ℕ) : YoungDiagram where
  cells := Finset.range d ×ˢ Finset.range m
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi : i₁ ≤ i₂, hj : j₁ ≤ j₂⟩ hcell
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hcell ⊢
    exact ⟨hi.trans_lt hcell.1, hj.trans_lt hcell.2⟩

@[simp]
theorem cells_rect (d m : ℕ) : (rect d m).cells = Finset.range d ×ˢ Finset.range m := (rfl)

@[simp]
theorem mem_rect {d m : ℕ} {c : ℕ × ℕ} : c ∈ rect d m ↔ c.1 < d ∧ c.2 < m := by simp [← mem_cells]

/-- The cell `(i, j)` given by indices `i : Fin d` and `j : Fin m` lies in the `d × m`
rectangle. -/
theorem mk_val_mem_rect {d m : ℕ} (i : Fin d) (j : Fin m) : ((i : ℕ), (j : ℕ)) ∈ rect d m :=
  mem_rect.2 ⟨i.isLt, j.isLt⟩

@[simp]
theorem transpose_rect (d m : ℕ) : (rect d m).transpose = rect m d := by ext; simp [and_comm]

@[simp]
theorem rect_zero_left (m : ℕ) : rect 0 m = ⊥ := by ext; simp

@[simp]
theorem rect_zero_right (d : ℕ) : rect d 0 = ⊥ := by ext; simp

@[simp]
theorem card_rect (d m : ℕ) : (rect d m).card = d * m := by simp [YoungDiagram.card]

@[simp]
theorem rowLen_rect (d m i : ℕ) : (rect d m).rowLen i = if i < d then m else 0 := by
  have h (j : ℕ) : j < (rect d m).rowLen i ↔ i < d ∧ j < m := by rw [← mem_iff_lt_rowLen, mem_rect]
  split_ifs with hi
  · have := h ((rect d m).rowLen i); have := h m; omega
  · have := h 0; omega

@[simp]
theorem colLen_rect (d m j : ℕ) : (rect d m).colLen j = if j < m then d else 0 := by
  rw [← rowLen_transpose, transpose_rect, rowLen_rect]

/-- A product over the cells of the `d × m` rectangle is a product over `Fin d × Fin m`. -/
@[to_additive /-- A sum over the cells of the `d × m` rectangle is a sum over `Fin d × Fin m`. -/]
theorem prod_cells_rect {M : Type*} [CommMonoid M] (d m : ℕ) (f : ℕ × ℕ → M) :
    ∏ c ∈ (rect d m).cells, f c = ∏ p : Fin d × Fin m, f ((p.1 : ℕ), (p.2 : ℕ)) := by
  rw [cells_rect, Finset.prod_product, Fintype.prod_prod_type, ← Fin.prod_univ_eq_prod_range]
  exact Fintype.prod_congr _ _ fun i => (Fin.prod_univ_eq_prod_range (fun j => f (i, j)) m).symm

/-- In the `d × m` rectangle, the arm of a cell `(i, j)` in one of its rows consists of the
`m - j - 1` cells to its right. -/
@[simp]
theorem armLength_rect {d m : ℕ} {c : ℕ × ℕ} (hc : c.1 < d) :
    (rect d m).armLength c = m - c.2 - 1 := by
  rw [armLength_def, rowLen_rect, ite_eq_left hc]

/-- In the `d × m` rectangle, the leg of a cell `(i, j)` in one of its columns consists of the
`d - i - 1` cells below it. -/
@[simp]
theorem legLength_rect {d m : ℕ} {c : ℕ × ℕ} (hc : c.2 < m) :
    (rect d m).legLength c = d - c.1 - 1 := by
  rw [legLength_def, colLen_rect, ite_eq_left hc]

/-- **The hook lengths of a rectangle**: the cell `(i, j)` of the `d × m` rectangle has hook length
`(d - 1 - i) + (m - 1 - j) + 1`. -/
@[simp]
theorem hookLength_rect {d m : ℕ} {c : ℕ × ℕ} (hc : c ∈ rect d m) :
    (rect d m).hookLength c = (d - 1 - c.1) + (m - 1 - c.2) + 1 := by
  rw [hookLength_def, armLength_rect (mem_rect.1 hc).1, legLength_rect (mem_rect.1 hc).2]
  omega

/-- **The product over the hook lengths of a rectangle**: for any function `f` of the hook
lengths, `∏_(c ∈ rect d m) f (h(c)) = ∏_(i < d) ∏_(j < m) f (i + j + 1)`, since the half turn of
the rectangle carries the cell `(i, j)` to a cell of hook length `i + j + 1`. -/
theorem prod_hookLength_rect {M : Type*} [CommMonoid M] (d m : ℕ) (f : ℕ → M) :
    ∏ c ∈ (rect d m).cells, f ((rect d m).hookLength c) =
      ∏ i ∈ Finset.range d, ∏ j ∈ Finset.range m, f (i + j + 1) := by
  rw [cells_rect, Finset.prod_product, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [hookLength_rect (mem_rect.2 ⟨Nat.sub_one_sub_lt_of_lt (Finset.mem_range.1 hi),
    Nat.sub_one_sub_lt_of_lt (Finset.mem_range.1 hj)⟩)]
  congr 1
  have := Finset.mem_range.1 hi
  have := Finset.mem_range.1 hj
  omega

/-- **The product over the shifted contents of a rectangle**: for any function `f` and any `k`,
`∏_((i, j) ∈ rect d m) f (d + k + j - i) = ∏_(i < d) ∏_(j < m) f (i + j + k + 1)`, since the
reflection `i ↦ d - 1 - i` of the rows carries the cell `(i, j)` to a cell `(i', j)` with
`d + k + j - i' = i + j + k + 1`. Specializing `f` to the `q`-integers `m ↦ [m]_q` gives the
shifted-content product of the hook-content formula for the rectangle in `d + k` variables. -/
theorem prod_cells_rect_apply_add_sub {M : Type*} [CommMonoid M] (d m k : ℕ) (f : ℕ → M) :
    ∏ c ∈ (rect d m).cells, f (d + k + c.2 - c.1) =
      ∏ i ∈ Finset.range d, ∏ j ∈ Finset.range m, f (i + j + k + 1) := by
  rw [cells_rect, Finset.prod_product, Finset.prod_comm, Finset.prod_comm (s := Finset.range d)]
  refine Finset.prod_congr rfl fun j _ => ?_
  dsimp only
  rw [show d + k + j = k + j + d by omega, Finset.prod_range_add_sub_eq]
  exact Finset.prod_congr rfl fun i _ => congrArg f (by omega)

/-- **A Young diagram fits in the `d × m` rectangle** exactly when it has at most `d` rows and its
first row has at most `m` cells. -/
theorem le_rect_iff {μ : YoungDiagram} {d m : ℕ} :
    μ ≤ rect d m ↔ μ.colLen 0 ≤ d ∧ μ.rowLen 0 ≤ m := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hd, hm⟩ c hc => ?_⟩
  · by_contra! hlt
    exact (mem_rect.mp (h (mem_iff_lt_colLen.mpr hlt))).1.false
  · by_contra! hlt
    exact (mem_rect.mp (h (mem_iff_lt_rowLen.mpr hlt))).2.false
  · have hrow := mem_iff_lt_rowLen.mp hc
    exact mem_rect.mpr ⟨(lt_colLen_zero_of_mem hc).trans_le hd,
      (hrow.trans_le (μ.rowLen_anti 0 c.1 c.1.zero_le)).trans_le hm⟩

/-- Diagrams in a one-row rectangle are indexed by their number of cells. -/
def rectOneEquivFin (m : ℕ) : Set.Iic (rect 1 m) ≃ Fin (m + 1) where
  toFun μ := ⟨μ.val.card, by
    rw [card_eq_rowLen_of_colLen_le_one (le_rect_iff.mp μ.property).1]
    have := (le_rect_iff.mp μ.property).2
    omega⟩
  invFun i := ⟨rect 1 i.val, le_rect_iff.mpr
    ⟨by simp [colLen_rect]; split_ifs <;> omega,
      by simp [rowLen_rect]; omega⟩⟩
  left_inv μ := by
    apply Subtype.ext
    apply rowLen_injective
    funext j
    have hrow := (le_rect_iff.mp μ.property).1
    by_cases hj : j = 0
    · subst j
      simp [card_eq_rowLen_of_colLen_le_one hrow]
    · rw [rowLen_rect, ite_eq_right (by omega),
        rowLen_eq_zero_iff.mpr (by omega : μ.val.colLen 0 ≤ j)]
  right_inv i := by apply Fin.ext; simp

@[simp] theorem rectOneEquivFin_apply_val (m : ℕ) (μ : Set.Iic (rect 1 m)) :
    (rectOneEquivFin m μ).val = μ.val.card := (rfl)

@[simp] theorem rectOneEquivFin_symm_apply_val (m : ℕ) (i : Fin (m + 1)) :
    ((rectOneEquivFin m).symm i).val = rect 1 i.val := (rfl)

/-- A horizontal strip over the empty diagram with `k` cells is the `k`-cell row. -/
theorem interlacedBy_bot_and_card_eq_iff {μ : YoungDiagram} {k : ℕ} :
    μ.InterlacedBy ⊥ ∧ μ.card = k ↔ μ = rect 1 k := by
  constructor
  · rintro ⟨h, hk⟩
    have hrow : μ.colLen 0 ≤ 1 := rowLen_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero (by simpa using h.rowLen_succ_le 0))
    have hlen : μ.rowLen 0 = k := (card_eq_rowLen_of_colLen_le_one hrow).symm.trans hk
    ext ⟨i, j⟩
    simp [mem_iff_of_colLen_le_one hrow, hlen, eq_comm, and_comm]
  · rintro rfl
    simp

/-- A vertical strip over the empty diagram with `k` cells is the `k`-cell column. -/
theorem isVerticalStrip_bot_and_card_eq_iff {μ : YoungDiagram} {k : ℕ} :
    μ.IsVerticalStrip ⊥ ∧ μ.card = k ↔ μ = rect k 1 := by
  simp only [isVerticalStrip_iff_interlacedBy_transpose,
    show (⊥ : YoungDiagram).transpose = ⊥ by ext c; simp]
  rw [← card_transpose μ, interlacedBy_bot_and_card_eq_iff,
    transpose_eq_iff_eq_transpose, transpose_rect]

end YoungDiagram

namespace TauCeti.BoundedSSYT

private def ofRectColsSSYT {n d m : ℕ} (C : Fin m →o (Fin d ↪o Fin n)) :
    SemistandardYoungTableau (YoungDiagram.rect d m) where
  entry i j := if h : i < d ∧ j < m then C ⟨j, h.2⟩ ⟨i, h.1⟩ else 0
  row_weak' {i j₁ j₂} hj hcell := by
    obtain ⟨hi, hj₂⟩ := YoungDiagram.mem_rect.1 hcell
    simp only [hi, hj₂, hj.trans hj₂, and_self, dite_true]
    exact Fin.le_def.1 (C.monotone (Fin.le_def.2 hj.le) ⟨i, hi⟩)
  col_strict' {i₁ i₂ j} hi hcell := by
    obtain ⟨hi₂, hj⟩ := YoungDiagram.mem_rect.1 hcell
    simp only [hi₂, hj, hi.trans hi₂, and_self, dite_true]
    exact Fin.lt_def.1 ((C ⟨j, hj⟩).strictMono hi)
  zeros' {i j} hnot := dite_eq_right (YoungDiagram.mem_rect.not.1 hnot)

@[simp]
private theorem ofRectColsSSYT_apply {n d m : ℕ} (C : Fin m →o (Fin d ↪o Fin n)) (i j : ℕ) :
    ofRectColsSSYT C i j = if h : i < d ∧ j < m then (C ⟨j, h.2⟩ ⟨i, h.1⟩ : ℕ) else 0 := rfl

private def ofRectCols {n d m : ℕ} (C : Fin m →o (Fin d ↪o Fin n)) :
    BoundedSSYT n (YoungDiagram.rect d m) :=
  ⟨ofRectColsSSYT C, fun i j hcell ↦ by
    obtain ⟨hi, hj⟩ := YoungDiagram.mem_rect.1 hcell
    rw [ofRectColsSSYT_apply, dite_eq_left ⟨hi, hj⟩]
    exact (C ⟨j, hj⟩ ⟨i, hi⟩).isLt⟩

@[simp]
private theorem ofRectCols_entry {n d m : ℕ} (C : Fin m →o (Fin d ↪o Fin n)) (i j : ℕ) :
    (ofRectCols C).val i j = if h : i < d ∧ j < m then (C ⟨j, h.2⟩ ⟨i, h.1⟩ : ℕ) else 0 := rfl

private def toRectCols {n d m : ℕ} (T : BoundedSSYT n (YoungDiagram.rect d m)) :
    Fin m →o (Fin d ↪o Fin n) where
  toFun c := OrderEmbedding.ofStrictMono
    (fun r : Fin d ↦ ⟨T.val r c, T.entry_lt (YoungDiagram.mem_rect.2 ⟨r.isLt, c.isLt⟩)⟩)
    fun _ r₂ hr ↦ Fin.lt_def.2 (T.val.col_strict hr (YoungDiagram.mem_rect.2 ⟨r₂.isLt, c.isLt⟩))
  monotone' _ c₂ hc r :=
    Fin.le_def.2 (T.val.row_weak_of_le hc (YoungDiagram.mem_rect.2 ⟨r.isLt, c₂.isLt⟩))

@[simp]
private theorem toRectCols_apply_apply {n d m : ℕ} (T : BoundedSSYT n (YoungDiagram.rect d m))
    (c : Fin m) (r : Fin d) :
    toRectCols T c r = ⟨T.val r c, T.entry_lt (YoungDiagram.mem_rect.2 ⟨r.isLt, c.isLt⟩)⟩ := rfl

/-- **Column-chain equivalence for rectangular semistandard tableaux.** A bounded semistandard Young
tableau of shape `YoungDiagram.rect d m` in the alphabet `{0, …, n - 1}` is the same data as a
monotone chain `Fin m →o (Fin d ↪o Fin n)` of `m` columns in the componentwise order. -/
def rectColsEquiv (n d m : ℕ) :
    (Fin m →o (Fin d ↪o Fin n)) ≃ BoundedSSYT n (YoungDiagram.rect d m) where
  toFun := ofRectCols
  invFun := toRectCols
  left_inv C := by ext c r; simp [r.isLt, c.isLt]
  right_inv T := by
    refine Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ ?_)
    simp only [ofRectCols_entry, toRectCols_apply_apply]
    by_cases h : i < d ∧ j < m
    · exact dite_eq_left h
    · exact (dite_eq_right h).trans (T.val.zeros (YoungDiagram.mem_rect.not.2 h)).symm

@[simp]
theorem rectColsEquiv_apply_entry {n d m : ℕ} (C : Fin m →o (Fin d ↪o Fin n)) (r : Fin d)
    (c : Fin m) : (rectColsEquiv n d m C).val r c = C c r := by simp [rectColsEquiv, r.isLt, c.isLt]

@[simp]
theorem rectColsEquiv_symm_apply_apply {n d m : ℕ} (T : BoundedSSYT n (YoungDiagram.rect d m))
    (c : Fin m) (r : Fin d) :
    (rectColsEquiv n d m).symm T c r =
      ⟨T.val r c, T.entry_lt (YoungDiagram.mem_rect.2 ⟨r.isLt, c.isLt⟩)⟩ := (rfl)

theorem val_rectColsEquiv_symm_apply_apply {n d m : ℕ} (T : BoundedSSYT n (YoungDiagram.rect d m))
    (c : Fin m) (r : Fin d) : ((rectColsEquiv n d m).symm T c r : ℕ) = T.val r c := (rfl)

end TauCeti.BoundedSSYT
