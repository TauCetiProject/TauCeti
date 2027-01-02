/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.CellPoset
public import TauCeti.Combinatorics.Young.FillingRows
public import TauCeti.Combinatorics.Young.Schensted.Basic

/-!
# Fillings of a Young diagram whose rows form a semistandard tableau

The rows `YoungDiagram.fillingRows` of a filling of a Young diagram are those of a semistandard
tableau, in the sense of `List.IsTableauRows`, exactly when the filling increases weakly along the
rows and strictly down the columns, which is to say that it is a P-partition of the poset of cells
(`TauCeti.IsPPartition`).

## Main results

* `YoungDiagram.isTableauRows_fillingRows_iff`: the rows form a semistandard tableau if and only if
  the filling is a P-partition for the labelling `Prod.bottomUpLabel`.
-/

public section

namespace YoungDiagram

open List

variable {μ : YoungDiagram} {α : Type*}

/-- **The rows of a filling form a semistandard tableau** if and only if the filling is a
P-partition of the cells for the bottom-up labelling, that is, if and only if it increases weakly
along the rows and strictly down the columns. -/
theorem isTableauRows_fillingRows_iff [Preorder α] {f : ↥μ.cells → α} :
    (fillingRows f).IsTableauRows ↔
      TauCeti.IsPPartition (fun c : ↥μ.cells => (c : ℕ × ℕ).bottomUpLabel) f := by
  refine ⟨fun h => ?_, fun h => ⟨?_, ?_, Pairwise.isChain ?_⟩⟩
  · refine isPPartition_of_rows_cols
      (fun _ _ hrow hcol => (Prod.bottomUpLabel_lt_of_row hrow hcol).not_gt) ?_ ?_
    · rintro ⟨⟨i, j⟩, hc⟩ ⟨⟨_, k⟩, hd⟩ rfl hjk
      have hi := lt_length_of_map_length_eq_rowLens (map_length_fillingRows f) hc
      have hs := h.sortedLE _ (getElem_mem hi)
      rw [getElem_fillingRows, sortedLE_ofFn_iff] at hs
      exact hs (a := ⟨j, mem_iff_lt_rowLen.mp hc⟩) (b := ⟨k, mem_iff_lt_rowLen.mp hd⟩) hjk.le
    · rintro ⟨⟨i, j⟩, hc⟩ ⟨⟨k, _⟩, hd⟩ rfl hik
      have hk := lt_length_of_map_length_eq_rowLens (map_length_fillingRows f) hd
      have habove := pairwise_iff_getElem.mp h.isChain.pairwise i k (hik.trans hk) hk hik
      simpa using habove.getElem_rel j (by simpa using mem_iff_lt_rowLen.mp hc)
        (by simpa using mem_iff_lt_rowLen.mp hd)
  · simp only [fillingRows_def, mem_ofFn, not_exists]
    intro i hi
    have := congrArg length hi
    rw [length_ofFn, length_nil, rowLen_eq_zero_iff] at this
    omega
  · simp only [fillingRows_def, forall_mem_ofFn_iff, sortedLE_ofFn_iff]
    exact fun i j k hjk => h.monotone (Subtype.mk_le_mk.mpr (Prod.mk_le_mk.mpr ⟨le_rfl, hjk⟩))
  · rw [fillingRows_def, pairwise_ofFn]
    refine fun i k hik => ⟨by simpa using μ.rowLen_anti i k hik.le, fun j _ _ => ?_⟩
    simpa using h.lt (Subtype.mk_lt_mk.mpr (Prod.mk_lt_mk_iff_left.mpr hik))
      (Prod.bottomUpLabel_lt_of_lt hik)

end YoungDiagram
