/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.LehmerCode
public import TauCeti.Combinatorics.Young.Cells

/-!
# The Rothe diagram of a permutation

The **Rothe diagram** of a permutation `σ` of a finite linear order is the set of cells `(i, σ j)`
for the inversions `(i, j)` of `σ`. In the matrix with a dot in each cell `(i, σ i)`, rows
indexed by positions and columns by letters, it consists of the cells `(i, c)` that lie strictly to
the left of the dot of their row, `c < σ i`, and strictly above the dot of their column,
`i < σ⁻¹ c`.

The diagram displays the inversion statistics of `σ` together: it has as many cells as `σ` has
inversions, its row counts are the Lehmer code of `σ`, and its column counts are the inversion
table. The transpose of the diagram of `σ` is the diagram of `σ⁻¹`, and the diagram determines `σ`.

For instance the diagram of the permutation `2 0 1` of `Fin 3` is `{(0, 0), (0, 1)}`, with row
counts `(2, 0, 0)` and column counts `(1, 1, 0)`.

## Main definitions

* `Equiv.Perm.rotheDiagram σ`: the Rothe diagram of a permutation `σ`.

## Main results

* `Equiv.Perm.mem_rotheDiagram`: the cells of the diagram are the `(i, c)` with `c < σ i` and
  `i < σ⁻¹ c`.
* `Equiv.Perm.card_rotheDiagram`: the number of cells is the number of inversions.
* `Equiv.Perm.card_rotheDiagram_row`, `Equiv.Perm.card_rotheDiagram_col`: the row counts are the
  Lehmer code, and the column counts are the inversion table.
* `Equiv.Perm.rotheDiagram_inv`: the diagram of `σ⁻¹` is the transpose of the diagram of `σ`.
* `Equiv.Perm.rotheDiagram_injective`: a permutation is determined by its diagram.
* `Equiv.Perm.rotheDiagram_eq_ofRowLens_of_antitone_lehmerCode`: if the Lehmer code is weakly
  decreasing, then the diagram is left-justified, with the code as its row lengths.
* `Equiv.Perm.lehmerCode_eq_of_rotheDiagram_eq_ofRowLens`: if the diagram is left-justified with
  row lengths `l`, then `l` is the Lehmer code.
* `Equiv.Perm.rotheDiagram_revPerm`: the diagram of the reversal of `Fin n` is a staircase.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.5, pp. 49–50.
* The statements follow the file `EnumerativeCombinatorics/Permutation/RotheDiagram.lean` of the
  Lean library <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0,
  commit 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa), in particular `mem_rotheDiagram`,
  `card_rotheDiagram_row_eq_permCode`, `card_rotheDiagram_column_eq_inversionTable`,
  `rotheDiagram_transpose`, `card_rotheDiagram` and `rotheDiagram_injective`. The left-justified
  diagrams follow `card_row_eq_of_rotheDiagram_eq` in the file
  `EnumerativeCombinatorics/Permutation/PatternAvoidance.lean` of the same library.
-/

public section

open Finset TauCeti

namespace Equiv.Perm

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The **Rothe diagram** of a permutation `σ`: the set of cells `(i, σ j)` for the inversions
`(i, j)` of `σ`, that is, for the pairs of positions `i < j` with `σ j < σ i`. -/
def rotheDiagram (σ : Perm ι) : Finset (ι × ι) :=
  (univ.inversions σ).map ((Equiv.refl ι).prodCongr σ).toEmbedding

/-- The Rothe diagram of `σ` is the image of the set of inversions of `σ` under the injective map
`(i, j) ↦ (i, σ j)`. -/
theorem rotheDiagram_def (σ : Perm ι) :
    σ.rotheDiagram = (univ.inversions σ).map ((Equiv.refl ι).prodCongr σ).toEmbedding :=
  (rfl)

/-- A cell `(i, c)` lies in the Rothe diagram of `σ` exactly when the letter `c` is smaller than
the letter `σ i` at the position `i` and stands to the right of it. -/
@[simp]
theorem mem_rotheDiagram {σ : Perm ι} {p : ι × ι} :
    p ∈ σ.rotheDiagram ↔ p.2 < σ p.1 ∧ p.1 < σ⁻¹ p.2 := by
  simp [rotheDiagram_def, and_comm]

/-- **The number of cells of the Rothe diagram is the number of inversions.** -/
@[simp]
theorem card_rotheDiagram (σ : Perm ι) : #σ.rotheDiagram = #(univ.inversions σ) := by
  rw [rotheDiagram_def, card_map]

/-- The Rothe diagram of `σ⁻¹` is the transpose of the Rothe diagram of `σ`. -/
theorem rotheDiagram_inv (σ : Perm ι) :
    σ⁻¹.rotheDiagram = σ.rotheDiagram.map (Equiv.prodComm ι ι).toEmbedding := by
  ext p
  simp [mem_map_equiv, and_comm]

/-- **The row counts of the Rothe diagram are the Lehmer code.** -/
@[simp]
theorem card_rotheDiagram_row (σ : Perm ι) (i : ι) :
    #{p ∈ σ.rotheDiagram | p.1 = i} = lehmerCode σ i := by
  rw [lehmerCode_apply, rotheDiagram_def, filter_map, card_map,
    ← card_map (Function.Embedding.sectR i ι)]
  congr 1
  ext ⟨k, j⟩
  aesop

/-- **The column counts of the Rothe diagram are the inversion table.** -/
@[simp]
theorem card_rotheDiagram_col (σ : Perm ι) (c : ι) :
    #{p ∈ σ.rotheDiagram | p.2 = c} = σ.inversionTable c := by
  rw [inversionTable_def, ← card_rotheDiagram_row, rotheDiagram_inv, filter_map, card_map]
  exact congrArg card (filter_congr fun p _ ↦ by simp)

/-- **A permutation is determined by its Rothe diagram.** -/
theorem rotheDiagram_injective : Function.Injective (rotheDiagram : Perm ι → Finset (ι × ι)) :=
  fun σ τ h ↦ lehmerCode_injective <| funext fun i ↦ by
    simp only [← card_rotheDiagram_row, h]

/-- Two permutations have the same Rothe diagram exactly when they are equal. -/
@[simp]
theorem rotheDiagram_inj {σ τ : Perm ι} : σ.rotheDiagram = τ.rotheDiagram ↔ σ = τ :=
  rotheDiagram_injective.eq_iff

/-- The Rothe diagram of the identity is empty. -/
@[simp]
theorem rotheDiagram_one : (1 : Perm ι).rotheDiagram = ∅ := by
  simp [rotheDiagram_def]

/-- The identity is the only permutation with an empty Rothe diagram. -/
@[simp]
theorem rotheDiagram_eq_empty_iff {σ : Perm ι} : σ.rotheDiagram = ∅ ↔ σ = 1 := by
  rw [← rotheDiagram_one, rotheDiagram_inj]

/-- If the Rothe diagram of `σ` is left-justified with row lengths `l`, that is, if it is the set of
cells `(i, c)` with `c < l i`, then `l` is the Lehmer code of `σ`. -/
theorem lehmerCode_eq_of_rotheDiagram_eq_ofRowLens {n : ℕ} {σ : Perm (Fin n)} {l : Fin n → ℕ}
    (h : σ.rotheDiagram = CellDiagram.ofRowLens l n) : lehmerCode σ = l := by
  ext i
  -- The cell `(i, σ i)` is not in the diagram, so `l i` is at most `σ i`.
  have hi : l i ≤ σ i := by simpa using (Finset.ext_iff.1 h (i, σ i)).not
  rw [← card_rotheDiagram_row, h, ← CellDiagram.rowLen_eq_card_filter,
    CellDiagram.rowLen_ofRowLens_of_le (hi.trans (σ i).is_lt.le)]

/-- The Rothe diagram of a permutation with weakly decreasing Lehmer code is left-justified, with
the code as its row lengths. -/
theorem rotheDiagram_eq_ofRowLens_of_antitone_lehmerCode {n : ℕ} {σ : Perm (Fin n)}
    (h : Antitone (lehmerCode σ)) :
    σ.rotheDiagram = CellDiagram.ofRowLens (lehmerCode σ) n := by
  -- The right-hand side is contained in the diagram, and it has as many cells.
  refine (eq_of_subset_of_card_le (fun p hp ↦ ?_) ?_).symm
  · rw [CellDiagram.mem_ofRowLens_iff] at hp
    refine mem_rotheDiagram.2
      ⟨Fin.lt_def.2 (hp.trans_le (lehmerCode_le_apply σ p.1)), lt_of_not_ge fun hi ↦ ?_⟩
    simpa using (hp.trans_le (h hi)).trans_le (lehmerCode_le_apply σ (σ⁻¹ p.2))
  · rw [card_rotheDiagram, card_univ_inversions_eq_sum_lehmerCode, CellDiagram.card_ofRowLens_of_le
      fun i ↦ (lehmerCode_le_apply σ i).trans (σ i).is_lt.le]

/-- The Rothe diagram of the reversal of `Fin n` is the staircase of the cells `(i, c)` with
`i + c < n - 1`. -/
theorem rotheDiagram_revPerm {n : ℕ} :
    (Fin.revPerm : Perm (Fin n)).rotheDiagram =
      ({p | (p.1 + p.2 : ℕ) < n - 1} : Finset (Fin n × Fin n)) := by
  ext p
  simp only [mem_rotheDiagram, mem_filter_univ, inv_def, Fin.revPerm_symm, Fin.revPerm_apply,
    Fin.lt_def, Fin.val_rev]
  omega

end Equiv.Perm
