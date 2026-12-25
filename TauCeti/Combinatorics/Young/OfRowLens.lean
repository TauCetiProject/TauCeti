/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Sort
public import TauCeti.Combinatorics.Young.Diagram

/-!
# Young diagrams from a bounded family of row lengths

Mathlib builds a Young diagram from a weakly decreasing `List ℕ` of row lengths
(`YoungDiagram.ofRowLens`) and reads that list back off a diagram (`YoungDiagram.rowLens`); the
two are inverse only after the *positive* entries are singled out, since `rowLens` never records
a row of length `0`.

Indexing the row lengths by `Fin n` rather than by a list removes that mismatch: a weakly
decreasing `f : Fin n → ℕ` is allowed to end in zeros, and `YoungDiagram.ofRowLensFin`
turns any such family into the diagram whose `i`-th row has length `f i` for `i < n` and which has
no row beyond. Reading the first `n` row lengths back off is then an honest inverse on the
diagrams with at most `n` rows — the form consumed when partitions with a bounded number of rows
are matched against weight data for `GL n`.

## Main definitions

* `YoungDiagram.ofRowLensFin`: the Young diagram with prescribed weakly decreasing row
  lengths `f : Fin n → ℕ` and no further rows.

## Main results

* `YoungDiagram.rowLen_ofRowLensFin` and
  `YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le`: the row lengths of `ofRowLensFin f hf`
  are `f` on `Fin n` and `0` beyond it; `YoungDiagram.rowLen_ofRowLensFin_of_eq_zero_of_le`
  reads them off at every index from a function on `ℕ` vanishing from `n` on.
* `YoungDiagram.exists_rowLen_eq`: every weakly decreasing `g : ℕ → ℕ` that reaches zero gives the
  row lengths of a Young diagram.
* `YoungDiagram.eq_of_rowLen_zero_eq_of_dropRows_one_eq`: a diagram is determined by its first row
  and the diagram below it.
* `YoungDiagram.existsUnique_rowLen_zero_eq_and_dropRows_one_eq`: any row at least as long as those
  of a diagram can be put on top of it, in exactly one way.
* `YoungDiagram.colLen_zero_ofRowLensFin_le` and
  `YoungDiagram.ofRowLensFin_rowLen`: `ofRowLensFin` lands in the diagrams with at most
  `n` rows, and is there inverse to reading off the first `n` row lengths.
* `YoungDiagram.card_ofRowLensFin`: its number of cells is `∑ i, f i`.
-/

public section

namespace YoungDiagram

variable {n : ℕ}

/-- The Young diagram whose first `n` rows have the prescribed weakly decreasing lengths
`f : Fin n → ℕ`, and which has no row beyond.  Unlike `YoungDiagram.ofRowLens`, the family `f`
may take the value `0`; such an entry simply contributes an empty row. -/
def ofRowLensFin (f : Fin n → ℕ) (hf : Antitone f) : _root_.YoungDiagram :=
  _root_.YoungDiagram.ofRowLens (List.ofFn f) hf.sortedGE_ofFn

/-- The rows of `ofRowLensFin f hf` indexed by `Fin n` have the prescribed lengths. -/
@[simp]
theorem rowLen_ofRowLensFin (f : Fin n → ℕ) (hf : Antitone f) (i : Fin n) :
    (ofRowLensFin f hf).rowLen i = f i := by
  have h : (i : ℕ) < (List.ofFn f).length := by simp
  simpa [ofRowLensFin] using
    _root_.YoungDiagram.rowLen_ofRowLens (w := List.ofFn f) (hw := hf.sortedGE_ofFn) ⟨i, h⟩

/-- The rows of `ofRowLensFin f hf` past the `n` prescribed ones are empty. -/
@[simp]
theorem rowLen_ofRowLensFin_eq_zero_of_le (f : Fin n → ℕ) (hf : Antitone f) {i : ℕ} (hi : n ≤ i) :
    (ofRowLensFin f hf).rowLen i = 0 := by
  by_contra h
  have hmem : ((i, 0) : ℕ × ℕ) ∈ ofRowLensFin f hf :=
    _root_.YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
  grind [ofRowLensFin, _root_.YoungDiagram.mem_ofRowLens, List.length_ofFn]

/-- If `g : ℕ → ℕ` vanishes from `n` on, the rows of `ofRowLensFin` of its restriction to `Fin n`
are given by `g` at every index. -/
theorem rowLen_ofRowLensFin_of_eq_zero_of_le {g : ℕ → ℕ} (hg : Antitone fun i : Fin n ↦ g i)
    (hg0 : ∀ i, n ≤ i → g i = 0) (i : ℕ) : (ofRowLensFin _ hg).rowLen i = g i := by
  by_cases hi : i < n
  · exact rowLen_ofRowLensFin _ hg ⟨i, hi⟩
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ hg (not_lt.mp hi), hg0 i (not_lt.mp hi)]

/-- **Weakly decreasing row lengths that reach zero are those of a Young diagram.** -/
theorem exists_rowLen_eq {g : ℕ → ℕ} (hg : Antitone g) (hn : g n = 0) :
    ∃ μ : _root_.YoungDiagram, ∀ i, μ.rowLen i = g i :=
  ⟨ofRowLensFin (fun i : Fin n => g i) fun _ _ h => hg h,
    rowLen_ofRowLensFin_of_eq_zero_of_le _ fun _ hi => Nat.le_zero.mp ((hg hi).trans_eq hn)⟩

/-- Two Young diagrams with the same first row and the same diagram below it are equal. -/
theorem eq_of_rowLen_zero_eq_of_dropRows_one_eq {μ ν : _root_.YoungDiagram}
    (h₀ : μ.rowLen 0 = ν.rowLen 0) (h : μ.dropRows 1 = ν.dropRows 1) : μ = ν := by
  refine rowLen_injective (funext fun i ↦ ?_)
  cases i with
  | zero => exact h₀
  | succ i => simpa [Nat.add_comm] using congrArg (rowLen · i) h

/-- **A Young diagram is its first row on top of the rest.** Above a diagram `μ` whose rows have
length at most `c` there is exactly one way to place a first row of length `c`. -/
theorem existsUnique_rowLen_zero_eq_and_dropRows_one_eq {μ : _root_.YoungDiagram} {c : ℕ}
    (h : μ.rowLen 0 ≤ c) : ∃! ν : _root_.YoungDiagram, ν.rowLen 0 = c ∧ ν.dropRows 1 = μ := by
  have hanti : Antitone fun i ↦ Nat.casesOn (motive := fun _ ↦ ℕ) i c μ.rowLen :=
    antitone_nat_of_succ_le fun i ↦ by
      cases i with
      | zero => exact h
      | succ i => exact μ.rowLen_anti _ _ i.le_succ
  obtain ⟨ν, hν⟩ := exists_rowLen_eq (n := μ.colLen 0 + 1) hanti (rowLen_eq_zero_iff.mpr le_rfl)
  have hνμ : ν.dropRows 1 = μ := rowLen_injective (funext fun i ↦ by
    rw [rowLen_dropRows, Nat.add_comm, hν])
  exact ⟨ν, ⟨hν 0, hνμ⟩, fun ρ ⟨hρ, hρμ⟩ ↦
    eq_of_rowLen_zero_eq_of_dropRows_one_eq (hρ.trans (hν 0).symm) (hρμ.trans hνμ.symm)⟩

/-- `ofRowLensFin f hf` has at most `n` rows. -/
theorem colLen_zero_ofRowLensFin_le (f : Fin n → ℕ) (hf : Antitone f) :
    (ofRowLensFin f hf).colLen 0 ≤ n :=
  rowLen_eq_zero_iff.mp (rowLen_ofRowLensFin_eq_zero_of_le f hf le_rfl)

/-- Reading the first `n` row lengths off a Young diagram with at most `n` rows recovers it. -/
theorem ofRowLensFin_rowLen (μ : _root_.YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    ofRowLensFin (fun i : Fin n => μ.rowLen i) (fun _ _ h => μ.rowLen_anti _ _ h) = μ := by
  refine rowLen_injective (funext fun i => ?_)
  by_cases hi : i < n
  · simpa using rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · grind [rowLen_ofRowLensFin_eq_zero_of_le, rowLen_eq_zero_iff]

/-- `ofRowLensFin f hf` has `∑ i, f i` cells. -/
@[simp]
theorem card_ofRowLensFin (f : Fin n → ℕ) (hf : Antitone f) :
    (ofRowLensFin f hf).card = ∑ i, f i := by
  rw [card_eq_sum_range_rowLen _ (colLen_zero_ofRowLensFin_le f hf),
    ← Fin.sum_univ_eq_sum_range (fun i => (ofRowLensFin f hf).rowLen i) n]
  exact Finset.sum_congr rfl fun i _ => rowLen_ofRowLensFin f hf i

end YoungDiagram

