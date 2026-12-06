/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.FunLike.Fintype
public import TauCeti.Combinatorics.Young.Tableau

/-!
# Standard Young tableaux

A standard Young tableau of shape `μ` is a bijective labeling of the cells of `μ` by
`Fin μ.card` that increases strictly from left to right and from top to bottom. This file
defines standard Young tableaux, their finite cardinality `standardCount`, and transposition. Its
underlying labeling is the existing `YoungTableau μ` type, so the general tableau API applies
without converting between parallel representations.

The labels are the elements of `Fin μ.card`, so they start at zero rather than at one as in the
classical convention.

## References

* [W. Fulton, *Young Tableaux*][fulton1997], Section 1.1.
* Mathlib's `Mathlib.Combinatorics.Young.YoungDiagram`, for Young diagrams and their
  transposition.
-/

public section

namespace TauCeti

/-- A standard Young tableau of shape `μ` is a bijective labeling of its cells by
`Fin μ.card`, strictly increasing along rows and columns. -/
structure StandardYoungTableau (μ : YoungDiagram) where
  /-- The underlying Young tableau. -/
  toTableau : YoungTableau μ
  /-- Labels increase strictly from left to right. -/
  row_strict' : ∀ {i j₁ j₂ : ℕ} (h : j₁ < j₂) (hcell : (i, j₂) ∈ μ),
    toTableau ⟨(i, j₁), μ.up_left_mem (by rfl) h.le hcell⟩ < toTableau ⟨(i, j₂), hcell⟩
  /-- Labels increase strictly from top to bottom. -/
  col_strict' : ∀ {i₁ i₂ j : ℕ} (h : i₁ < i₂) (hcell : (i₂, j) ∈ μ),
    toTableau ⟨(i₁, j), μ.up_left_mem h.le (by rfl) hcell⟩ < toTableau ⟨(i₂, j), hcell⟩

namespace StandardYoungTableau

instance instFunLike {μ : YoungDiagram} :
    FunLike (StandardYoungTableau μ) ↥μ.cells (Fin μ.card) where
  coe T := T.toTableau
  coe_injective T U h := by
    cases T with
    | mk e _ _ =>
      cases U with
      | mk e' _ _ =>
        congr
        exact Equiv.ext fun c => congrFun h c

/-- The underlying function of a standard Young tableau is its underlying tableau. -/
@[simp]
theorem coe_toTableau {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    ⇑T.toTableau = T :=
  rfl

/-- Evaluating the underlying tableau agrees with evaluating the standard tableau. -/
@[simp]
theorem toTableau_apply {μ : YoungDiagram} (T : StandardYoungTableau μ) (c : ↥μ.cells) :
    T.toTableau c = T c :=
  rfl

/-- Transporting a standard tableau across a shape equality preserves its numeric entries. -/
@[simp]
theorem apply_cast_val {μ ν : YoungDiagram} (h : μ = ν)
    (T : StandardYoungTableau μ) (d : ↥ν.cells) :
    ((h ▸ T) d).val = (T ⟨d.val, h.symm ▸ d.property⟩).val := by
  subst ν
  rfl

/-- Two standard Young tableaux are equal when all of their entries agree. -/
@[ext]
theorem ext {μ : YoungDiagram} {T U : StandardYoungTableau μ} (h : ∀ c, T c = U c) : T = U :=
  DFunLike.ext T U h

/-- A standard Young tableau is determined by its underlying tableau. -/
theorem toTableau_injective {μ : YoungDiagram} :
    Function.Injective (toTableau : StandardYoungTableau μ → YoungTableau μ) :=
  fun T U h => ext fun c => by rw [← toTableau_apply, h, toTableau_apply]

/-- The entries of a standard Young tableau form a bijection. -/
theorem bijective {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    Function.Bijective T :=
  T.toTableau.bijective

/-- The entries of a standard Young tableau are injective. -/
theorem injective {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    Function.Injective T :=
  T.toTableau.injective

/-- Every label occurs in a standard Young tableau. -/
theorem surjective {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    Function.Surjective T :=
  T.toTableau.surjective

/-- Entries of a standard Young tableau increase strictly from left to right. -/
theorem row_strict {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {i j₁ j₂ : ℕ} (h : j₁ < j₂) (hcell : (i, j₂) ∈ μ) :
    T ⟨(i, j₁), μ.up_left_mem (by rfl) h.le hcell⟩ < T ⟨(i, j₂), hcell⟩ :=
  T.row_strict' h hcell

/-- Entries of a standard Young tableau increase strictly from top to bottom. -/
theorem col_strict {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {i₁ i₂ j : ℕ} (h : i₁ < i₂) (hcell : (i₂, j) ∈ μ) :
    T ⟨(i₁, j), μ.up_left_mem h.le (by rfl) hcell⟩ < T ⟨(i₂, j), hcell⟩ :=
  T.col_strict' h hcell

/-- Transpose a standard Young tableau by swapping its rows and columns while preserving its
labels: its underlying tableau is `YoungTableau.transpose`. -/
def transpose {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    StandardYoungTableau μ.transpose where
  toTableau := YoungTableau.transpose T.toTableau
  row_strict' h hcell := by
    simpa only [YoungTableau.transpose_apply, YoungDiagram.transposeCellsEquiv_apply, Prod.swap,
      Fin.cast_lt_cast, toTableau_apply] using
      T.col_strict h (YoungDiagram.mem_transpose.mp hcell)
  col_strict' h hcell := by
    simpa only [YoungTableau.transpose_apply, YoungDiagram.transposeCellsEquiv_apply, Prod.swap,
      Fin.cast_lt_cast, toTableau_apply] using
      T.row_strict h (YoungDiagram.mem_transpose.mp hcell)

/-- The underlying tableau of the transpose of a standard Young tableau is the transpose of its
underlying tableau. -/
@[simp]
theorem transpose_toTableau {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    T.transpose.toTableau = YoungTableau.transpose T.toTableau :=
  (rfl)

/-- Transposition preserves the numeric label of each cell. -/
@[simp]
theorem transpose_apply_val {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (c : ↥μ.transpose.cells) : (T.transpose c).val =
      (T ⟨c.val.swap, YoungDiagram.mem_transpose.mp c.property⟩).val :=
  calc
    (T.transpose c).val = (T.transpose.toTableau c).val :=
      congrArg Fin.val (toTableau_apply T.transpose c).symm
    _ = (T ⟨c.val.swap, YoungDiagram.mem_transpose.mp c.property⟩).val := by
      simp only [transpose, YoungTableau.transpose_apply, YoungDiagram.transposeCellsEquiv_apply,
        Fin.val_cast, toTableau_apply]

private def untranspose {μ : YoungDiagram} (T : StandardYoungTableau μ.transpose) :
    StandardYoungTableau μ where
  toTableau :=
    μ.transposeCellsEquiv.symm.trans
      (T.toTableau.trans (finCongr (YoungDiagram.card_transpose μ)))
  row_strict' h hcell := by
    simpa only [Equiv.trans_apply, YoungDiagram.transposeCellsEquiv_symm_apply, Prod.swap,
      finCongr_apply, Fin.cast_lt_cast, toTableau_apply] using
      T.col_strict h (YoungDiagram.mem_transpose.mpr hcell)
  col_strict' h hcell := by
    simpa only [Equiv.trans_apply, YoungDiagram.transposeCellsEquiv_symm_apply, Prod.swap,
      finCongr_apply, Fin.cast_lt_cast, toTableau_apply] using
      T.row_strict h (YoungDiagram.mem_transpose.mpr hcell)

private theorem untranspose_apply_val {μ : YoungDiagram}
    (T : StandardYoungTableau μ.transpose) (c : ↥μ.cells) : (untranspose T c).val =
      (T ⟨c.val.swap, YoungDiagram.mem_transpose.mpr c.property⟩).val :=
  calc
    (untranspose T c).val = ((untranspose T).toTableau c).val :=
      congrArg Fin.val (toTableau_apply (untranspose T) c).symm
    _ = (T ⟨c.val.swap, YoungDiagram.mem_transpose.mpr c.property⟩).val := by
      simp only [untranspose, Equiv.trans_apply, YoungDiagram.transposeCellsEquiv_symm_apply,
        finCongr_apply, Fin.val_cast, toTableau_apply]

/-- Transposition is an equivalence between standard Young tableaux of conjugate shapes. -/
def transposeEquiv (μ : YoungDiagram) :
    StandardYoungTableau μ ≃ StandardYoungTableau μ.transpose where
  toFun := transpose
  invFun := untranspose
  left_inv T := by
    apply DFunLike.ext
    intro c
    apply Fin.ext
    simp only [untranspose_apply_val, transpose_apply_val, Prod.swap_swap]
  right_inv T := by
    apply DFunLike.ext
    intro c
    apply Fin.ext
    simp only [transpose_apply_val, untranspose_apply_val, Prod.swap_swap]

/-- The forward map of `transposeEquiv` is tableau transposition. -/
@[simp]
theorem transposeEquiv_apply {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    transposeEquiv μ T = T.transpose :=
  by simp [transposeEquiv]

/-- The inverse transpose equivalence swaps cells while preserving their numeric labels. -/
@[simp]
theorem transposeEquiv_symm_apply_val {μ : YoungDiagram}
    (T : StandardYoungTableau μ.transpose) (c : ↥μ.cells) : (((transposeEquiv μ).symm T) c).val =
      (T ⟨c.val.swap, YoungDiagram.mem_transpose.mpr c.property⟩).val :=
  untranspose_apply_val T c

/-- Standard Young tableaux of a fixed shape form a finite type. -/
noncomputable instance instFintype (μ : YoungDiagram) :
    Fintype (StandardYoungTableau μ) :=
  FunLike.fintype (StandardYoungTableau μ)

end StandardYoungTableau

/-- The number of standard Young tableaux of shape `μ`. -/
noncomputable def standardCount (μ : YoungDiagram) : ℕ :=
  Fintype.card (StandardYoungTableau μ)

/-- The number of standard Young tableaux is the cardinality of their finite type. -/
theorem standardCount_def (μ : YoungDiagram) :
    standardCount μ = Fintype.card (StandardYoungTableau μ) :=
  by simp only [standardCount]

/-- Transposing a Young diagram does not change its number of standard Young tableaux. -/
@[simp]
theorem standardCount_transpose (μ : YoungDiagram) :
    standardCount μ.transpose = standardCount μ :=
  Fintype.card_congr (StandardYoungTableau.transposeEquiv μ).symm

end TauCeti
