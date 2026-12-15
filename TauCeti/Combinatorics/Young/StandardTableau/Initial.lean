/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.Order
public import TauCeti.Combinatorics.Young.StandardTableau.Reading

/-!
# Initial diagrams of column-reading tableaux

A column-reading initial diagram consists of complete columns followed by an initial segment
of one column. The explicit row-length formula below controls the difference between its
first and last rows, which is needed for paths constrained to a Young alcove.
-/

public section

namespace TauCeti.StandardYoungTableau

variable {μ : YoungDiagram}

/-- The column-reading prefix before a cell contains the earlier columns and the cells
above it in the same column. -/
theorem mem_initialDiagram_colSuperstandard_iff (b : ↥μ.cells) {c : ℕ × ℕ} :
    c ∈ (colSuperstandard μ).initialDiagram (colSuperstandard μ b) ↔
      c ∈ μ ∧ (c.2 < b.val.2 ∨ c.2 = b.val.2 ∧ c.1 < b.val.1) := by
  rw [mem_initialDiagram_iff_exists_lt]
  constructor
  · rintro ⟨hc, hlt⟩
    refine ⟨hc, ?_⟩
    have hval := Fin.lt_def.mp hlt
    simp only [colSuperstandard_apply_val] at hval
    rcases lt_trichotomy c.2 b.val.2 with h | h | h
    · exact Or.inl h
    · right
      refine ⟨h, ?_⟩
      simp only [YoungDiagram.readingIndex_def, h, Prod.fst_swap, Prod.snd_swap] at hval
      omega
    · have hrev := YoungDiagram.readingIndex_lt_readingIndex_of_fst_lt
        (μ := μ.transpose) (c := b.val.swap) (d := c.swap) (by simp) h
      omega
  · rintro ⟨hc, h⟩
    refine ⟨hc, Fin.lt_def.mpr ?_⟩
    simp only [colSuperstandard_apply_val]
    rcases h with h | ⟨hcol, hrow⟩
    · exact YoungDiagram.readingIndex_lt_readingIndex_of_fst_lt
        (μ := μ.transpose) (by simpa using hc) h
    · exact YoungDiagram.readingIndex_lt_readingIndex_of_snd_lt hcol hrow

/-- Row lengths of a column-reading prefix: complete earlier columns, and one extra cell
in each row above the cutoff cell. -/
theorem rowLen_initialDiagram_colSuperstandard (b : ↥μ.cells) (r : ℕ) :
    ((colSuperstandard μ).initialDiagram (colSuperstandard μ b)).rowLen r =
      min (μ.rowLen r) b.val.2 + if r < b.val.1 then 1 else 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := b
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_initialDiagram_colSuperstandard_iff,
    YoungDiagram.mem_iff_lt_rowLen]
  have hb := YoungDiagram.mem_iff_lt_rowLen.mp hab
  by_cases hr : r < a
  · have hmono := μ.rowLen_anti r a hr.le
    rw [ite_eq_left hr, min_eq_right (by omega : b ≤ μ.rowLen r)]
    simp only [hr, and_true]
    omega
  · simp [hr, lt_min_iff]

end TauCeti.StandardYoungTableau
