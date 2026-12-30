/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Descent
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
import TauCeti.Combinatorics.Young.StandardTableau.Order

/-!
# Descents and major index of a standard Young tableau

Let `T` be a standard Young tableau with `n` cells, labelled by `0, …, n - 1`. A *descent* of `T` is
a label `i` such that the cell labelled `i + 1` lies in a row strictly below the row of the cell
labelled `i`. The **major index** of `T` is the sum of `i + 1` over its descents `i`, and the
**comajor index** is the sum of `n - 1 - i`. With labels counted from `1`, a descent `s` contributes
`s` to the major index and `n - s` to the comajor index.

The descents are those of the word of row indices, for the reversed order of the rows, and the two
indices are the ones of `TauCeti.maj` and `TauCeti.comaj` at this descent set.

The number of descents of a tableau of shape `μ` is at least the number of rows of `μ` minus one
(`TauCeti.StandardYoungTableau.colLen_zero_le_card_descents_add_one`) and at most the number of
cells outside the top row (`TauCeti.StandardYoungTableau.card_descents_add_rowLen_zero_le`).

For example, the standard tableaux of shape `(2, 1)` are the one with rows `0 1 / 2`, with the
single descent `1`, major index `2` and comajor index `1`, and the one with rows `0 2 / 1`, with the
single descent `0`, major index `1` and comajor index `2`.

## Main definitions

* `TauCeti.StandardYoungTableau.descents`: the set of descents of a standard Young tableau.
* `TauCeti.StandardYoungTableau.majorIndex`: the major index of a standard Young tableau.
* `TauCeti.StandardYoungTableau.comajorIndex`: the comajor index of a standard Young tableau.
* `TauCeti.standardDescentCount`: the number of standard Young tableaux of a given shape with a
  given descent set. Summed over the descent sets it is the number of all standard tableaux
  (`TauCeti.sum_standardDescentCount`).

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19.
-/

public section

open Finset

namespace TauCeti

namespace StandardYoungTableau

open YoungTableau

variable {μ : YoungDiagram}

/-- The **descents** of a standard Young tableau `T`, with labels counted from `0`: the labels `i`
such that the label `i + 1` lies in a row strictly below the row of the label `i`. -/
def descents (T : StandardYoungTableau μ) : Finset ℕ :=
  descentSet (OrderDual.toDual ∘ rowIndex T.toTableau)

/-- A label `i` is a descent of `T` exactly when `i + 1` is a label and lies in a row strictly below
the row of `i`. -/
@[simp]
theorem mem_descents {T : StandardYoungTableau μ} {i : ℕ} :
    i ∈ T.descents ↔
      ∃ h : i + 1 < μ.card,
        rowIndex T.toTableau ⟨i, by omega⟩ < rowIndex T.toTableau ⟨i + 1, h⟩ := by
  simp only [descents, mem_descentSet, Function.comp_apply, OrderDual.toDual_lt_toDual]

/-- For consecutive labels `i` and `j = i + 1`, the label `i` is a descent of `T` exactly when `j`
lies in a row strictly below the row of `i`. -/
theorem mem_descents_iff_lt {T : StandardYoungTableau μ} {i j : Fin μ.card}
    (hij : (j : ℕ) = i + 1) :
    (i : ℕ) ∈ T.descents ↔ rowIndex T.toTableau i < rowIndex T.toTableau j := by
  rw [descents, mem_descentSet_iff_lt hij, Function.comp_apply, Function.comp_apply,
    OrderDual.toDual_lt_toDual]

/-- A label `i` is a descent of `T` exactly when some cell labelled `i + 1` lies in a row strictly
below the row of a cell labelled `i`. -/
theorem mem_descents_iff_exists_cells {T : StandardYoungTableau μ} {i : ℕ} :
    i ∈ T.descents ↔
      ∃ c d : ↥μ.cells, (T c : ℕ) = i ∧ (T d : ℕ) = i + 1 ∧ c.val.1 < d.val.1 := by
  have hrow (c : ↥μ.cells) : rowIndex T.toTableau (T c) = c.val.1 := by
    rw [← toTableau_apply, rowIndex_apply]
  constructor
  · intro h
    obtain ⟨h', hlt⟩ := mem_descents.mp h
    obtain ⟨c, hc⟩ := T.surjective ⟨i, by omega⟩
    obtain ⟨d, hd⟩ := T.surjective ⟨i + 1, h'⟩
    rw [← hc, ← hd, hrow, hrow] at hlt
    exact ⟨c, d, by rw [hc], by rw [hd], hlt⟩
  · rintro ⟨c, d, rfl, hd, hlt⟩
    rwa [mem_descents_iff_lt hd, hrow, hrow]

/-- The descents of a standard Young tableau with `n` cells lie in `{0, …, n - 2}`. -/
theorem descents_subset_range (T : StandardYoungTableau μ) :
    T.descents ⊆ Finset.range (μ.card - 1) := by
  rw [descents]
  exact descentSet_subset_range _

/-- A standard Young tableau of shape `μ` has at most as many descents as `μ` has cells outside its
top row. -/
theorem card_descents_add_rowLen_zero_le (T : StandardYoungTableau μ) :
    #T.descents + μ.rowLen 0 ≤ μ.card := by
  have h : T.descents ⊆
      ({d | ¬d.val.1 = 0} : Finset ↥μ.cells).image fun d => (T d : ℕ) - 1 := fun i hi => by
    obtain ⟨c, d, -, hd, hlt⟩ := mem_descents_iff_exists_cells.mp hi
    exact mem_image.mpr ⟨d, by simp; omega, by omega⟩
  have hrow : #({d | d.val.1 = 0} : Finset ↥μ.cells) = μ.rowLen 0 := by
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row, univ_eq_attach,
      filter_attach (fun c : ℕ × ℕ => c.1 = 0), card_map, card_attach]
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset ↥μ.cells)) (·.val.1 = 0)
  rw [hrow, card_univ, Fintype.card_coe] at hcard
  have := (card_le_card h).trans card_image_le
  rw [YoungDiagram.card]
  omega

/-- A standard Young tableau of shape `μ` has at least one descent for each row of `μ` below the
top one. -/
theorem colLen_zero_le_card_descents_add_one (T : StandardYoungTableau μ) :
    μ.colLen 0 ≤ #T.descents + 1 := by
  have hmem (r : Fin (μ.colLen 0 - 1)) : ((r : ℕ) + 1, 0) ∈ μ :=
    YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have hpos (r : Fin (μ.colLen 0 - 1)) : 0 < (T ⟨(r + 1, 0), hmem r⟩ : ℕ) :=
    Nat.zero_lt_of_lt (T.col_strict (Nat.succ_pos r) (hmem r))
  have h : #(univ : Finset (Fin (μ.colLen 0 - 1))) ≤ #T.descents := by
    refine card_le_card_of_injOn (fun r => (T ⟨(r + 1, 0), hmem r⟩ : ℕ) - 1) (fun r _ => ?_)
      fun r _ s _ hrs => ?_
    · -- The label before the first one of row `r + 1` lies in a higher row.
      have hr := hpos r
      obtain ⟨c, hc⟩ := T.surjective ⟨(T ⟨(r + 1, 0), hmem r⟩ : ℕ) - 1, by omega⟩
      refine mem_descents_iff_exists_cells.mpr
        ⟨c, ⟨(r + 1, 0), hmem r⟩, by rw [hc], by dsimp only; omega, ?_⟩
      by_contra! hle
      have := T.strictMono_toTableau.monotone (a := ⟨(r + 1, 0), hmem r⟩) (b := c)
        ⟨hle, Nat.zero_le _⟩
      rw [toTableau_apply, toTableau_apply, hc, Fin.le_def] at this
      dsimp only at this
      omega
    · have hr := hpos r
      have hs := hpos s
      have := T.injective (Fin.ext (by dsimp only at hrs; omega) :
        T ⟨(r + 1, 0), hmem r⟩ = T ⟨(s + 1, 0), hmem s⟩)
      simpa [Fin.ext_iff] using this
  rw [card_univ, Fintype.card_fin] at h
  omega

/-- The **major index** of a standard Young tableau `T`: the sum of `i + 1` over its descents `i`,
counted from `0`. -/
def majorIndex (T : StandardYoungTableau μ) : ℕ :=
  maj T.descents

/-- The major index of `T` is the major index of its descent set. -/
theorem majorIndex_eq_maj (T : StandardYoungTableau μ) : T.majorIndex = maj T.descents := by
  rw [majorIndex]

/-- The major index of `T` is the sum of `i + 1` over its descents `i`. -/
theorem majorIndex_eq_sum (T : StandardYoungTableau μ) :
    T.majorIndex = ∑ i ∈ T.descents, (i + 1) := by
  rw [majorIndex, maj_def]

/-- The **comajor index** of a standard Young tableau `T` with `n` cells: the sum of `n - 1 - i`
over its descents `i`, counted from `0`. -/
def comajorIndex (T : StandardYoungTableau μ) : ℕ :=
  comaj T.descents μ.card

/-- The comajor index of `T` is the comajor index of its descent set. -/
theorem comajorIndex_eq_comaj (T : StandardYoungTableau μ) :
    T.comajorIndex = comaj T.descents μ.card := by
  rw [comajorIndex]

/-- The comajor index of `T` is the sum of `μ.card - 1 - i` over its descents `i`. -/
theorem comajorIndex_eq_sum (T : StandardYoungTableau μ) :
    T.comajorIndex = ∑ i ∈ T.descents, (μ.card - 1 - i) := by
  rw [comajorIndex, comaj_def]

/-- The major and comajor indices of a standard Young tableau add up to its number of cells times
its number of descents. -/
theorem majorIndex_add_comajorIndex (T : StandardYoungTableau μ) :
    T.majorIndex + T.comajorIndex = μ.card * T.descents.card :=
  maj_add_comaj fun _ hi => by
    have := (mem_descents.mp hi).1
    omega

end StandardYoungTableau

/-! ### Counting tableaux by their descent set -/

/-- The number of standard Young tableaux of shape `μ` with descent set `S`, the descents being
counted from `0`. -/
noncomputable def standardDescentCount (μ : YoungDiagram) (S : Finset ℕ) : ℕ :=
  #{T : StandardYoungTableau μ | T.descents = S}

/-- The descent count is the number of standard Young tableaux with the given descent set. -/
theorem standardDescentCount_def (μ : YoungDiagram) (S : Finset ℕ) :
    standardDescentCount μ S = #{T : StandardYoungTableau μ | T.descents = S} := by
  rw [standardDescentCount]

/-- No standard Young tableau with `n` cells has a descent set that is not contained in
`{0, …, n - 2}`. -/
theorem standardDescentCount_eq_zero {μ : YoungDiagram} {S : Finset ℕ}
    (hS : ¬S ⊆ range (μ.card - 1)) :
    standardDescentCount μ S = 0 := by
  rw [standardDescentCount, card_eq_zero, filter_eq_empty_iff]
  rintro T - rfl
  exact hS T.descents_subset_range

/-- **The numbers of standard Young tableaux with given descent set** add up to the number of all
standard Young tableaux of the shape. -/
theorem sum_standardDescentCount (μ : YoungDiagram) :
    ∑ S ∈ (range (μ.card - 1)).powerset, standardDescentCount μ S = standardCount μ := by
  simp only [standardDescentCount]
  rw [standardCount_def, ← card_univ]
  exact (card_eq_sum_card_fiberwise fun T _ => mem_powerset.mpr T.descents_subset_range).symm

end TauCeti
