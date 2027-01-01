/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Enumerative.LinearExtension.Basic
public import TauCeti.Combinatorics.Enumerative.PPartition
public import TauCeti.Combinatorics.Young.SemistandardTableau
public import TauCeti.Combinatorics.Young.StandardTableau.Descent
import TauCeti.Combinatorics.Young.PPartition
import TauCeti.Combinatorics.Young.StandardTableau.Order

/-!
# The poset of cells of a Young diagram

The cells of a Young diagram `μ`, the subtype `↥μ.cells` of `ℕ × ℕ`, form a finite poset under the
componentwise order: `(i, j) ≤ (i', j')` when the second cell lies weakly below and weakly to the
right of the first. Two kinds of tableaux of shape `μ` are structures on this poset.

* Its linear extensions are the standard Young tableaux
  (`TauCeti.StandardYoungTableau.linearExtensionEquiv`): the linear extension of a standard tableau
  lists the cells by increasing label.
* For a labelling `γ` of the cells that never decreases from left to right along a row and decreases
  from top to bottom down each column, its `(P, γ)`-partitions in the sense of
  `TauCeti.IsPPartition` are the fillings that increase weakly along rows and strictly down columns,
  that is, the semistandard Young tableaux (`TauCeti.BoundedSSYT.pPartitionEquiv`).

One such labelling reads the rows from the bottom up, each from left to right
(`YoungDiagram.bottomUpLabel`). For this labelling the descents of the word of labels along the
linear extension of a standard tableau `T` are the descents of `T`
(`TauCeti.StandardYoungTableau.descentSet_bottomUpLabel_comp`).

## Main definitions

* `YoungDiagram.bottomUpLabel`: the labelling of the cells that reads the rows from the bottom up.
* `TauCeti.BoundedSSYT.pPartitionEquiv`: bounded semistandard tableaux are P-partitions.
* `TauCeti.StandardYoungTableau.linearExtensionEquiv`: standard tableaux are linear extensions.

## Main results

* `TauCeti.natCard_linExt_cells`: the poset of cells of `μ` has `standardCount μ` linear extensions.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Proposition 7.10.3(b), and §7.19, the proof
  of Theorem 7.19.7.
* `TauCeti.natCard_linExt_cells` is the statement `numSYT_eq_numLinearExtensions` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/YoungTableau/StandardTableauCount.lean`, by Colin Defant
  (Apache-2.0).

The two equivalences and the labelling by rows from the bottom up are adapted, for straight shapes,
from the skew-shape formalization by Jeremy Meza in Tau Ceti pull request #56448.
-/

public section

open TauCeti Function

namespace YoungDiagram

variable {μ : YoungDiagram}

/-- The labelling of the cells of a Young diagram that **reads the rows from the bottom up**, each
row from left to right: the cell `(i, j)` has the label `(i, j)`, compared lexicographically for the
reversed order of the rows. -/
def bottomUpLabel (c : ↥μ.cells) : ℕᵒᵈ ×ₗ ℕ :=
  toLex (OrderDual.toDual c.val.1, c.val.2)

/-- The bottom-up label of the cell `(i, j)` is `(i, j)`, in the lexicographic order for the
reversed order of the rows. -/
theorem bottomUpLabel_def (c : ↥μ.cells) :
    bottomUpLabel c = toLex (OrderDual.toDual c.val.1, c.val.2) := by
  rfl

/-- The bottom-up label of `c` is smaller than that of `d` exactly when `c` lies in a lower row, or
in the same row and further left. -/
@[simp]
theorem bottomUpLabel_lt_bottomUpLabel_iff {c d : ↥μ.cells} :
    bottomUpLabel c < bottomUpLabel d ↔
      d.val.1 < c.val.1 ∨ c.val.1 = d.val.1 ∧ c.val.2 < d.val.2 := by
  simp only [bottomUpLabel, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual,
    OrderDual.toDual_inj]

/-- Distinct cells have distinct bottom-up labels. -/
theorem bottomUpLabel_injective : Injective (bottomUpLabel (μ := μ)) := fun c d h => by
  simpa only [bottomUpLabel, toLex_inj, Prod.mk.injEq, OrderDual.toDual_inj, ← Prod.ext_iff,
    ← Subtype.ext_iff] using h

/-- The bottom-up labels increase from left to right along each row. -/
theorem bottomUpLabel_lt_of_row {c d : ↥μ.cells} (hrow : c.val.1 = d.val.1)
    (hcol : c.val.2 < d.val.2) : bottomUpLabel c < bottomUpLabel d :=
  bottomUpLabel_lt_bottomUpLabel_iff.mpr (.inr ⟨hrow, hcol⟩)

/-- The bottom-up labels decrease from top to bottom. -/
theorem bottomUpLabel_lt_of_lt {c d : ↥μ.cells} (hrow : c.val.1 < d.val.1) :
    bottomUpLabel d < bottomUpLabel c :=
  bottomUpLabel_lt_bottomUpLabel_iff.mpr (.inl hrow)

/-- A filling of the cells that increases weakly along the rows and strictly down the columns is a
P-partition, for a labelling that never decreases from left to right along a row. -/
theorem isPPartition_of_rows_cols {L σ : Type*} [LT L] [Preorder σ] {γ : ↥μ.cells → L}
    {f : ↥μ.cells → σ}
    (hγ : ∀ c d : ↥μ.cells, c.val.1 = d.val.1 → c.val.2 < d.val.2 → ¬ γ d < γ c)
    (hrow : ∀ c d : ↥μ.cells, c.val.1 = d.val.1 → c.val.2 < d.val.2 → f c ≤ f d)
    (hcol : ∀ c d : ↥μ.cells, c.val.2 = d.val.2 → c.val.1 < d.val.1 → f c < f d) :
    IsPPartition γ f := by
  -- The cells of `μ` are those of the skew shape `μ / ⊥`.
  let e := μ.sdiffBotCellsEquiv
  refine IsPPartition.of_comp (w := e) (fun c d h => ?_) <|
    TauCeti.isPPartition_of_rows_cols (fun c d => ?_) (fun c d => ?_) fun c d => ?_
  · simpa only [e, sdiffBotCellsEquiv_symm_apply, Subtype.mk_lt_mk, Subtype.coe_lt_coe] using h
  · simpa only [e, comp_apply, sdiffBotCellsEquiv_apply] using hγ (e c) (e d)
  · simpa only [e, comp_apply, sdiffBotCellsEquiv_apply] using hrow (e c) (e d)
  · simpa only [e, comp_apply, sdiffBotCellsEquiv_apply] using hcol (e c) (e d)

end YoungDiagram

namespace TauCeti

variable {μ : YoungDiagram}

namespace BoundedSSYT

variable {n : ℕ} {L : Type*} [LT L] {γ : ↥μ.cells → L}

/-- The entries of a bounded semistandard tableau form a P-partition of the cells, for a labelling
that never decreases from left to right along a row. -/
private theorem isPPartition (T : BoundedSSYT n μ)
    (hrow : ∀ c d : ↥μ.cells, c.val.1 = d.val.1 → c.val.2 < d.val.2 → ¬ γ d < γ c) :
    IsPPartition (σ := Fin n) γ fun c => ⟨T.val c.val.1 c.val.2, T.entry_lt c.property⟩ :=
  YoungDiagram.isPPartition_of_rows_cols hrow
    (fun _ d h h' => T.val.entry_le_of_le h.le h'.le d.property) fun c d h h' => by
      simpa only [h, Fin.mk_lt_mk] using T.val.col_strict h' d.property

/-- The semistandard tableau with the values of a P-partition of the cells as its entries, for a
labelling that decreases down each column. -/
private def ofIsPPartition
    (hcol : ∀ c d : ↥μ.cells, c.val.2 = d.val.2 → c.val.1 < d.val.1 → γ d < γ c)
    {f : ↥μ.cells → Fin n} (hf : IsPPartition γ f) : SemistandardYoungTableau μ where
  entry i j := if h : (i, j) ∈ μ.cells then f ⟨(i, j), h⟩ else 0
  row_weak' {i j₁ j₂} hj h := by
    have h₁ : (i, j₁) ∈ μ.cells := μ.up_left_mem le_rfl hj.le h
    have h₂ : (i, j₂) ∈ μ.cells := h
    rw [dite_eq_left h₁, dite_eq_left h₂]
    exact hf.monotone (Subtype.mk_le_mk.mpr (Prod.mk_le_mk.mpr ⟨le_rfl, hj.le⟩))
  col_strict' {i₁ i₂ j} hi h := by
    have h₁ : (i₁, j) ∈ μ.cells := μ.up_left_mem hi.le le_rfl h
    have h₂ : (i₂, j) ∈ μ.cells := h
    rw [dite_eq_left h₁, dite_eq_left h₂]
    exact hf.lt (Subtype.mk_lt_mk.mpr (Prod.mk_lt_mk_iff_left.mpr hi))
      (hcol ⟨_, h₁⟩ ⟨_, h₂⟩ rfl hi)
  zeros' h := dite_eq_right h

private theorem ofIsPPartition_apply
    (hcol : ∀ c d : ↥μ.cells, c.val.2 = d.val.2 → c.val.1 < d.val.1 → γ d < γ c)
    {f : ↥μ.cells → Fin n} (hf : IsPPartition γ f) (c : ↥μ.cells) :
    ofIsPPartition hcol hf c.val.1 c.val.2 = f c :=
  dite_eq_left c.property

/-- **Bounded semistandard tableaux are P-partitions**: for a labelling `γ` of the cells of `μ` that
never decreases from left to right along a row and decreases from top to bottom down each column,
the semistandard Young tableaux of shape `μ` with entries below `n` correspond to the
`(P, γ)`-partitions of the poset of cells with values in `Fin n`. A tableau goes to its entries. -/
def pPartitionEquiv
    (hrow : ∀ c d : ↥μ.cells, c.val.1 = d.val.1 → c.val.2 < d.val.2 → ¬ γ d < γ c)
    (hcol : ∀ c d : ↥μ.cells, c.val.2 = d.val.2 → c.val.1 < d.val.1 → γ d < γ c) :
    BoundedSSYT n μ ≃ {f : ↥μ.cells → Fin n // IsPPartition γ f} where
  toFun T := ⟨_, isPPartition T hrow⟩
  invFun f := ⟨ofIsPPartition hcol f.property, fun i j h =>
    (ofIsPPartition_apply hcol f.property ⟨(i, j), h⟩).trans_lt (f.val _).isLt⟩
  left_inv T := Subtype.ext <| SemistandardYoungTableau.ext fun i j => by
    by_cases h : (i, j) ∈ μ
    · exact ofIsPPartition_apply hcol (isPPartition T hrow) ⟨(i, j), h⟩
    · rw [SemistandardYoungTableau.zeros _ h, SemistandardYoungTableau.zeros _ h]
  right_inv f := Subtype.ext <| funext fun c => Fin.ext <| ofIsPPartition_apply hcol f.property c

/-- The P-partition of a bounded semistandard tableau takes, on each cell, the entry of the tableau
there. -/
@[simp]
theorem coe_pPartitionEquiv_apply
    (hrow : ∀ c d : ↥μ.cells, c.val.1 = d.val.1 → c.val.2 < d.val.2 → ¬ γ d < γ c)
    (hcol : ∀ c d : ↥μ.cells, c.val.2 = d.val.2 → c.val.1 < d.val.1 → γ d < γ c)
    (T : BoundedSSYT n μ) (c : ↥μ.cells) :
    (pPartitionEquiv hrow hcol T).val c = ⟨T.val c.val.1 c.val.2, T.entry_lt c.property⟩ :=
  (rfl)

/-- The bounded semistandard tableau of a P-partition `f` has entry `f c` on each cell `c`. -/
@[simp]
theorem coe_pPartitionEquiv_symm_apply
    (hrow : ∀ c d : ↥μ.cells, c.val.1 = d.val.1 → c.val.2 < d.val.2 → ¬ γ d < γ c)
    (hcol : ∀ c d : ↥μ.cells, c.val.2 = d.val.2 → c.val.1 < d.val.1 → γ d < γ c)
    (f : {f : ↥μ.cells → Fin n // IsPPartition γ f}) (c : ↥μ.cells) :
    ((pPartitionEquiv hrow hcol).symm f).val c.val.1 c.val.2 = f.val c :=
  ofIsPPartition_apply hcol f.property c

end BoundedSSYT

namespace StandardYoungTableau

open YoungTableau YoungDiagram

/-- **Standard Young tableaux are linear extensions** of the poset of cells: inverting the labelling
identifies the standard Young tableaux of shape `μ` with the bijections `w : Fin μ.card ≃ ↥μ.cells`
whose inverse is strictly monotone for the componentwise order. -/
def linearExtensionEquiv :
    StandardYoungTableau μ ≃ {w : Fin μ.card ≃ ↥μ.cells // StrictMono w.symm} where
  toFun T := ⟨T.toTableau.symm, T.strictMono_toTableau⟩
  invFun w :=
    { toTableau := w.val.symm
      row_strict' := fun h _ => w.property (Subtype.mk_lt_mk.mpr (Prod.mk_lt_mk_iff_right.mpr h))
      col_strict' := fun h _ => w.property (Subtype.mk_lt_mk.mpr (Prod.mk_lt_mk_iff_left.mpr h)) }
  left_inv _ := toTableau_injective (Equiv.symm_symm _)
  right_inv _ := Subtype.ext (Equiv.symm_symm _)

/-- The linear extension of a standard Young tableau is its inverse labelling. -/
@[simp]
theorem coe_linearExtensionEquiv_apply (T : StandardYoungTableau μ) :
    (linearExtensionEquiv T).val = T.toTableau.symm :=
  (rfl)

/-- The standard Young tableau of a linear extension `w` labels the cells by `w.symm`. -/
@[simp]
theorem toTableau_linearExtensionEquiv_symm_apply
    (w : {w : Fin μ.card ≃ ↥μ.cells // StrictMono w.symm}) :
    (linearExtensionEquiv.symm w).toTableau = w.val.symm :=
  (rfl)

/-- **The descents of a standard tableau are those of its word of labels**: along the linear
extension of `T`, the bottom-up label of the cells decreases from the cell of `i` to the cell of
`i + 1` exactly when `i` is a descent of `T`. -/
@[simp]
theorem descentSet_bottomUpLabel_comp (T : StandardYoungTableau μ) :
    descentSet (bottomUpLabel ∘ T.toTableau.symm) = T.descents := by
  ext i
  rw [mem_descentSet, mem_descents]
  refine exists_congr fun h => ?_
  rw [comp_apply, comp_apply, bottomUpLabel_lt_bottomUpLabel_iff, ← rowIndex_def, ← rowIndex_def,
    ← colIndex_def, ← colIndex_def, or_iff_left_iff_imp]
  -- in a common row, the label `i + 1` cannot lie to the left of the label `i`
  rintro ⟨hrow, hcol⟩
  exact absurd ((T.lt_iff_colIndex_lt hrow).mpr hcol) (by simp [Fin.lt_def])

end StandardYoungTableau

/-- The poset of cells of `μ` has as many linear extensions as there are standard Young tableaux of
shape `μ`. -/
@[simp]
theorem natCard_linExt_cells (μ : YoungDiagram) :
    Nat.card (LinExt ↥μ.cells μ.card) = standardCount μ := by
  rw [standardCount_def, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr StandardYoungTableau.linearExtensionEquiv.symm

end TauCeti
