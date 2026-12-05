/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.ColumnStrictFilling

/-!
# Leading rows of Young diagrams and fillings

Dropping the first `q` rows shifts the remaining rows up by `q` and subtracts `q` from
all column heights, truncated at zero. A column-strict filling of the tail extends to the
original diagram by fixing the first letters in every column and shifting the other letters.
The extended fillings are exactly those with their row numbers in the leading cells.
-/

public section

namespace YoungDiagram

/-- The diagram obtained by deleting the first `q` rows and shifting the rest up. -/
def dropRows (μ : YoungDiagram) (q : ℕ) : YoungDiagram where
  cells := (μ.cells.filter fun p ↦ q ≤ p.1).image fun p ↦ (p.1 - q, p.2)
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨u, v⟩ hle hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem ⊢
    obtain ⟨⟨a, b⟩, hab, he⟩ := hmem
    rw [Finset.mem_filter, mem_cells] at hab
    have hi := (Prod.mk_le_mk.mp hle).1
    have hj := (Prod.mk_le_mk.mp hle).2
    have ha := congrArg Prod.fst he
    have hb := congrArg Prod.snd he
    dsimp at ha hb hab hi hj
    exact ⟨(q + u, v), Finset.mem_filter.mpr
      ⟨(mem_cells _).mpr (μ.up_left_mem (by omega) (by omega) hab.1), by simp⟩,
      by simp⟩

/-- A cell of the tail corresponds to the cell `q` rows lower in the original diagram. -/
@[simp]
theorem mem_dropRows {μ : YoungDiagram} {q i j : ℕ} :
    (i, j) ∈ μ.dropRows q ↔ (q + i, j) ∈ μ := by
  rw [← mem_cells, dropRows, Finset.mem_image]
  simp only [Finset.mem_filter, mem_cells]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, hq⟩, h⟩
    obtain ⟨ha, rfl⟩ := Prod.mk.inj h
    have : a = q + i := by omega
    rwa [this] at hab
  · exact fun h ↦ ⟨(q + i, j), ⟨h, by simp⟩, by simp⟩

/-- Each column loses exactly the cells that lie in the removed rows. -/
@[simp]
theorem colLen_dropRows (μ : YoungDiagram) (q j : ℕ) :
    (μ.dropRows q).colLen j = μ.colLen j - q := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← mem_iff_lt_colLen, mem_dropRows, mem_iff_lt_colLen]
  omega

/-- The row lengths of the tail are those of the corresponding rows of the original diagram. -/
@[simp]
theorem rowLen_dropRows (μ : YoungDiagram) (q i : ℕ) :
    (μ.dropRows q).rowLen i = μ.rowLen (q + i) := by
  apply eq_of_forall_lt_iff
  intro j
  simp only [← mem_iff_lt_rowLen, mem_dropRows]

/-- Dropping zero rows leaves the diagram unchanged. -/
@[simp]
theorem dropRows_zero (μ : YoungDiagram) : μ.dropRows 0 = μ := by
  ext ⟨i, j⟩
  simp

end YoungDiagram

namespace TauCeti

namespace ColumnStrictFilling

variable {μ : YoungDiagram} {q N : ℕ}

private def addLeadingRowsEntry (S : ColumnStrictFilling N (μ.dropRows q))
    (i j : ℕ) (h : (i, j) ∈ μ) : Fin (q + N) :=
  if hi : i < q then Fin.castAdd N ⟨i, hi⟩
  else Fin.natAdd q (S.filling (i - q) j (YoungDiagram.mem_dropRows.mpr (by
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt hi)])))

private theorem addLeadingRowsEntry_strict (S : ColumnStrictFilling N (μ.dropRows q))
    {i₁ i₂ j : ℕ} (h₁ : (i₁, j) ∈ μ) (h₂ : (i₂, j) ∈ μ) (hlt : i₁ < i₂) :
    addLeadingRowsEntry S i₁ j h₁ < addLeadingRowsEntry S i₂ j h₂ := by
  unfold addLeadingRowsEntry
  split_ifs with h₁' h₂' h₂'
  · exact Fin.lt_def.mpr hlt
  · exact Fin.lt_def.mpr (h₁'.trans_le (Nat.le_add_right ..))
  · omega
  · exact Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp
      (S.filling_col_strict _ _ (by omega))) q)

/-- Put the letters `0, …, q - 1` in the available leading rows of each column and
shift all letters of the tail filling up by `q`. -/
def addLeadingRows (S : ColumnStrictFilling N (μ.dropRows q)) : ColumnStrictFilling (q + N) μ :=
  ofFilling (addLeadingRowsEntry S) (addLeadingRowsEntry_strict S)

/-- A leading cell of the extended filling contains its row number. -/
@[simp]
theorem filling_addLeadingRows_of_lt (S : ColumnStrictFilling N (μ.dropRows q))
    {i j : ℕ} (h : (i, j) ∈ μ) (hi : i < q) :
    (addLeadingRows S).filling i j h = Fin.castAdd N ⟨i, hi⟩ := by
  rw [addLeadingRows, filling_ofFilling _ (addLeadingRowsEntry_strict S), addLeadingRowsEntry,
    dite_eq_left hi]

/-- A tail cell of the extended filling contains the corresponding shifted letter. -/
@[simp]
theorem filling_addLeadingRows_add (S : ColumnStrictFilling N (μ.dropRows q))
    {i j : ℕ} (h : (i, j) ∈ μ.dropRows q) :
    (addLeadingRows S).filling (q + i) j (YoungDiagram.mem_dropRows.mp h) =
      Fin.natAdd q (S.filling i j h) := by
  rw [addLeadingRows, filling_ofFilling _ (addLeadingRowsEntry_strict S), addLeadingRowsEntry,
    dite_eq_right (by omega : ¬ q + i < q)]
  congr 1
  exact (by simp only [Nat.add_sub_cancel_left])

/-- The extension by leading rows is injective on fillings. -/
theorem addLeadingRows_injective : Function.Injective
    (addLeadingRows : ColumnStrictFilling N (μ.dropRows q) → ColumnStrictFilling (q + N) μ) := by
  intro S T h
  apply ColumnStrictFilling.ext
  intro i j hij
  have he := congrArg (fun U : ColumnStrictFilling (q + N) μ ↦
    U.filling (q + i) j (YoungDiagram.mem_dropRows.mp hij)) h
  rw [filling_addLeadingRows_add S hij, filling_addLeadingRows_add T hij] at he
  exact Fin.natAdd_injective _ _ he

/-- The letter in a cell of a column-strict filling is at least its row index. -/
theorem le_filling_val (S : ColumnStrictFilling N μ) {i j : ℕ} (h : (i, j) ∈ μ) :
    i ≤ (S.filling i j h : ℕ) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hp := μ.up_left_mem (Nat.le_succ i) le_rfl h
    exact Nat.succ_le_of_lt ((ih hp).trans_lt
      (S.filling_col_strict hp h (Nat.lt_succ_self i)))

/-- A filling comes from the leading-row extension exactly when every leading cell
contains its row number. -/
theorem mem_range_addLeadingRows_iff (S : ColumnStrictFilling (q + N) μ) :
    S ∈ Set.range (addLeadingRows : ColumnStrictFilling N (μ.dropRows q) → _) ↔
    ∀ i j (h : (i, j) ∈ μ), i < q → (S.filling i j h : ℕ) = i := by
  constructor
  · rintro ⟨T, rfl⟩ i j h hi
    simp [filling_addLeadingRows_of_lt T h hi]
  · intro hs
    let entry (i j : ℕ) (h : (i, j) ∈ μ.dropRows q) : Fin N :=
      ⟨(S.filling (q + i) j (YoungDiagram.mem_dropRows.mp h) : ℕ) - q, by
        have ha := (S.filling (q + i) j (YoungDiagram.mem_dropRows.mp h)).isLt
        have hb := S.le_filling_val (YoungDiagram.mem_dropRows.mp h)
        omega⟩
    have he {i₁ i₂ j : ℕ} (h₁ : (i₁, j) ∈ μ.dropRows q) (h₂ : (i₂, j) ∈ μ.dropRows q)
        (hlt : i₁ < i₂) : entry i₁ j h₁ < entry i₂ j h₂ := by
      have hm₁ := YoungDiagram.mem_dropRows.mp h₁
      have hm₂ := YoungDiagram.mem_dropRows.mp h₂
      have hb := S.le_filling_val hm₁
      have hlt' := Fin.lt_def.mp (S.filling_col_strict hm₁ hm₂ (Nat.add_lt_add_left hlt q))
      exact Fin.lt_def.mpr (by dsimp only [entry]; omega)
    let T := ofFilling entry he
    refine ⟨T, ColumnStrictFilling.ext fun i j h ↦ ?_⟩
    by_cases hi : i < q
    · rw [filling_addLeadingRows_of_lt T h hi]
      exact Fin.ext (hs _ _ h hi).symm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
      rw [filling_addLeadingRows_add T (YoungDiagram.mem_dropRows.mpr h)]
      dsimp only [T]
      rw [filling_ofFilling entry he]
      apply Fin.ext
      exact Nat.add_sub_of_le (le_trans (Nat.le_add_right q k) (S.le_filling_val h))

end ColumnStrictFilling

end TauCeti
