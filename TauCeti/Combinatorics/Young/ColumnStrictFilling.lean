/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Hom.PowersetCard
public import TauCeti.Combinatorics.Young.Kostka

/-!
# Column-strict fillings of a Young diagram

A *column-strict filling* of a Young diagram `μ` by the letters `0, …, N - 1`
(`TauCeti.ColumnStrictFilling N μ`) is a filling whose entries increase strictly down each column.
It is recorded by its columns: the set `S j` of the `μ.colLen j` letters of each column `j`, listed
in increasing order down the column. No condition links different columns. These fillings index the
basis tensors of the tensor product over the columns `j` of the exterior powers
`⋀^{μ.colLen j} R^N`.

## Main definitions

* `TauCeti.ColumnStrictFilling N μ`: the column-strict fillings of `μ` in `N` letters.
* `TauCeti.ColumnStrictFilling.filling`: the filling itself, cell by cell.
* `TauCeti.ColumnStrictFilling.ofFilling`: the column-strict filling with given cell values.
* `TauCeti.ColumnStrictFilling.ofBoundedSSYT`: the column-strict filling of a semistandard
  tableau.

## Main results

* `TauCeti.ColumnStrictFilling.filling_col_strict`: the entries increase strictly down each column.
* `TauCeti.ColumnStrictFilling.filling_ofFilling` and
  `TauCeti.ColumnStrictFilling.ofFilling_filling`: `ofFilling` has the given cell values, and
  rebuilds a column-strict filling from its cells.
* `TauCeti.ColumnStrictFilling.ext`: column-strict fillings with the same cell values are equal.
-/

public section

open Set.powersetCard

namespace TauCeti

/-- A **column-strict filling** of the Young diagram `μ` by the letters `0, …, N - 1`, recorded by
its columns: the set `S j` of the `μ.colLen j` letters of each column `j` of `μ`. Listed in
increasing order down each column, they give a filling whose columns increase strictly
(`TauCeti.ColumnStrictFilling.filling`). -/
abbrev ColumnStrictFilling (N : ℕ) (μ : YoungDiagram) : Type :=
  ∀ j : Fin (μ.rowLen 0), Set.powersetCard (Fin N) (μ.colLen j)

namespace ColumnStrictFilling

variable {N : ℕ} {μ : YoungDiagram}

/-- The filling of `μ` by letters of a column-strict filling: the cell `(i, j)` holds the `i`-th
smallest letter of the column set `S j`. -/
def filling (S : ColumnStrictFilling N μ) (i j : ℕ) (h : (i, j) ∈ μ) : Fin N :=
  ofFinEmbEquiv.symm
    (S ⟨j, (YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le (μ.rowLen_anti 0 i (Nat.zero_le i))⟩)
    ⟨i, YoungDiagram.mem_iff_lt_colLen.mp h⟩

@[simp]
theorem filling_apply (S : ColumnStrictFilling N μ) (j : Fin (μ.rowLen 0))
    (a : Fin (μ.colLen j)) (h : ((a : ℕ), (j : ℕ)) ∈ μ) :
    S.filling a j h = ofFinEmbEquiv.symm (S j) a :=
  (rfl)

/-- **Column-strict fillings are determined by their cell values.** -/
theorem ext {S T : ColumnStrictFilling N μ}
    (h : ∀ i j (hij : (i, j) ∈ μ), S.filling i j hij = T.filling i j hij) : S = T := by
  funext j
  refine ofFinEmbEquiv.symm.injective (DFunLike.ext _ _ fun a ↦ ?_)
  have hj := h a j (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt)
  rwa [filling_apply, filling_apply] at hj

/-- **The entries of a column-strict filling increase strictly down each column.** -/
theorem filling_col_strict (S : ColumnStrictFilling N μ) {i₁ i₂ j : ℕ} (h₁ : (i₁, j) ∈ μ)
    (h₂ : (i₂, j) ∈ μ) (hlt : i₁ < i₂) : S.filling i₁ j h₁ < S.filling i₂ j h₂ := by
  rw [filling, filling]
  exact (ofFinEmbEquiv.symm _).lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hlt)

/-- The cell values `f`, read down a column `j`, increase strictly when they do in every column. -/
private theorem strictMono_column (f : ∀ i j : ℕ, (i, j) ∈ μ → Fin N)
    (hf : ∀ {i₁ i₂ j : ℕ} (h₁ : (i₁, j) ∈ μ) (h₂ : (i₂, j) ∈ μ), i₁ < i₂ →
      f i₁ j h₁ < f i₂ j h₂) (j : Fin (μ.rowLen 0)) :
    StrictMono fun a : Fin (μ.colLen j) ↦ f a j (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt) :=
  fun _ _ hab ↦ hf _ _ hab

/-- The column-strict filling with the cell values `f`, whose columns increase strictly. -/
def ofFilling (f : ∀ i j : ℕ, (i, j) ∈ μ → Fin N)
    (hf : ∀ {i₁ i₂ j : ℕ} (h₁ : (i₁, j) ∈ μ) (h₂ : (i₂, j) ∈ μ), i₁ < i₂ →
      f i₁ j h₁ < f i₂ j h₂) :
    ColumnStrictFilling N μ := fun j ↦
  ofFinEmbEquiv (OrderEmbedding.ofStrictMono
    (fun a : Fin (μ.colLen j) ↦ f a j (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt))
    (strictMono_column f hf j))

/-- The column-strict filling with the cell values `f` has the cell values `f`. -/
@[simp]
theorem filling_ofFilling (f : ∀ i j : ℕ, (i, j) ∈ μ → Fin N)
    (hf : ∀ {i₁ i₂ j : ℕ} (h₁ : (i₁, j) ∈ μ) (h₂ : (i₂, j) ∈ μ), i₁ < i₂ →
      f i₁ j h₁ < f i₂ j h₂) (i j : ℕ) (h : (i, j) ∈ μ) :
    (ofFilling f hf).filling i j h = f i j h := by
  rw [filling, ofFilling, Equiv.symm_apply_apply, OrderEmbedding.coe_ofStrictMono]

/-- A column-strict filling is the column-strict filling with its own cell values. -/
@[simp]
theorem ofFilling_filling (S : ColumnStrictFilling N μ) :
    ofFilling S.filling S.filling_col_strict = S :=
  ext (filling_ofFilling _ _)

/-- The entries of a semistandard tableau, read as letters, increase strictly down each column. -/
private theorem boundedSSYT_col_strict (U : BoundedSSYT N μ) {i₁ i₂ j : ℕ} (h₁ : (i₁, j) ∈ μ)
    (h₂ : (i₂, j) ∈ μ) (hlt : i₁ < i₂) :
    (⟨U.val i₁ j, U.entry_lt h₁⟩ : Fin N) < ⟨U.val i₂ j, U.entry_lt h₂⟩ :=
  Fin.mk_lt_mk.mpr (U.val.col_strict hlt h₂)

/-- The column-strict filling of a semistandard tableau, whose columns increase strictly. -/
def ofBoundedSSYT (U : BoundedSSYT N μ) : ColumnStrictFilling N μ :=
  ofFilling (fun i j h ↦ ⟨U.val i j, U.entry_lt h⟩) (boundedSSYT_col_strict U)

/-- The column-strict filling of a semistandard tableau has the entries of the tableau. -/
@[simp]
theorem filling_ofBoundedSSYT_apply (U : BoundedSSYT N μ) (i j : ℕ) (h : (i, j) ∈ μ) :
    (ofBoundedSSYT U).filling i j h = ⟨U.val i j, U.entry_lt h⟩ := by
  rw [ofBoundedSSYT]
  exact filling_ofFilling _ (boundedSSYT_col_strict U) i j h

end ColumnStrictFilling

end TauCeti
