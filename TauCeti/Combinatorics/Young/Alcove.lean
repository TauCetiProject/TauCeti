/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.Content
public import TauCeti.Combinatorics.Young.StandardTableau.Initial

/-!
# Admissible Young paths in a Hecke alcove

The `(k, l)` Young alcove consists of diagrams with at most `k` rows and first-to-last
row difference at most `l - k`. An admissible standard tableau records a path that stays
in this alcove at every stage, including its endpoint. An admissible endpoint alone does
not make every tableau admissible.

For `k < l`, every alcove diagram has an admissible path: read its columns in order.
During the full-height columns a prefix has row difference at most one; afterwards its
last row already has its final length. This gives occurrence of every reduced alcove
label as well, without using generic Hecke projectors at a root of unity.

## References

* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988),
  349–383, Section 3, for the admissible Young paths.
-/

public section

namespace YoungDiagram

/-- Membership in the `(k, l)` Young alcove for the root-of-unity Hecke path model.
Rows are numbered from zero, so the last of the `k` rows has index `k - 1`. -/
def IsHeckeAdmissible (μ : YoungDiagram) (k l : ℕ) : Prop :=
  μ.colLen 0 ≤ k ∧ μ.rowLen 0 ≤ μ.rowLen (k - 1) + (l - k)

/-- The height and width conditions defining the Young alcove. -/
theorem isHeckeAdmissible_iff (μ : YoungDiagram) (k l : ℕ) :
    μ.IsHeckeAdmissible k l ↔
      μ.colLen 0 ≤ k ∧ μ.rowLen 0 ≤ μ.rowLen (k - 1) + (l - k) :=
  (Iff.rfl)

/-- The empty diagram belongs to every Young alcove. -/
@[simp]
theorem isHeckeAdmissible_bot (k l : ℕ) : (⊥ : YoungDiagram).IsHeckeAdmissible k l := by
  simp [isHeckeAdmissible_iff]

/-- If `μ` and `ν` have at most `k` rows and `ν` is obtained from `μ` by adding `d` columns
of height `k` (`ν.rowLen i = μ.rowLen i + d` for `i < k`), then `ν` lies in the `(k, l)`
alcove exactly when `μ` does. -/
theorem isHeckeAdmissible_iff_of_rowLen_eq_add {μ ν : YoungDiagram} {k l d : ℕ}
    (hμ : μ.colLen 0 ≤ k) (hν : ν.colLen 0 ≤ k)
    (h : ∀ i < k, ν.rowLen i = μ.rowLen i + d) :
    ν.IsHeckeAdmissible k l ↔ μ.IsHeckeAdmissible k l := by
  by_cases hk : k = 0
  · subst k
    simp [isHeckeAdmissible_iff, hμ, hν]
  rw [isHeckeAdmissible_iff, isHeckeAdmissible_iff, and_iff_right hν, and_iff_right hμ,
    h 0 (by omega), h (k - 1) (by omega)]
  omega

/-- In the `(k, l)` alcove with `k ≤ l`, the shifted row lengths `rowLen r - r` of rows
`r < k` lie within `l - 1` of each other. These are the contents of the cells that can be added
at the ends of those rows. -/
theorem IsHeckeAdmissible.abs_rowLen_sub_sub_le {μ : YoungDiagram} {k l : ℕ}
    (hμ : μ.IsHeckeAdmissible k l) (hkl : k ≤ l) {r r' : ℕ} (hr : r < k) (hr' : r' < k) :
    |((μ.rowLen r : ℤ) - r) - ((μ.rowLen r' : ℤ) - r')| ≤ l - 1 := by
  have hw := hμ.2
  have h₀ := μ.rowLen_anti 0 (min r r') (Nat.zero_le _)
  have h₁ := μ.rowLen_anti (max r r') (k - 1) (by omega)
  rw [abs_le]
  rcases le_total r r' with h | h
  · have h₂ := μ.rowLen_anti r r' h
    rw [min_eq_left h] at h₀
    rw [max_eq_right h] at h₁
    constructor <;> omega
  · have h₂ := μ.rowLen_anti r' r h
    rw [min_eq_right h] at h₀
    rw [max_eq_left h] at h₁
    constructor <;> omega

end YoungDiagram

namespace TauCeti.StandardYoungTableau

variable {μ : YoungDiagram} {k l : ℕ}

/-- A standard tableau is an admissible Hecke path when its endpoint and every strict
initial diagram belong to the `(k, l)` Young alcove. -/
def IsHeckeAdmissible (T : StandardYoungTableau μ) (k l : ℕ) : Prop :=
  μ.IsHeckeAdmissible k l ∧ ∀ i : Fin μ.card, (T.initialDiagram i).IsHeckeAdmissible k l

/-- Admissibility tests all initial shapes as well as the endpoint. -/
theorem isHeckeAdmissible_iff (T : StandardYoungTableau μ) (k l : ℕ) :
    T.IsHeckeAdmissible k l ↔
      μ.IsHeckeAdmissible k l ∧ ∀ i : Fin μ.card, (T.initialDiagram i).IsHeckeAdmissible k l :=
  (Iff.rfl)

/-- A column-reading prefix of an alcove diagram remains in the alcove, including while
an initial full-height column is only partly filled. -/
theorem isHeckeAdmissible_initialDiagram_colSuperstandard
    (hkl : k < l) (hμ : μ.IsHeckeAdmissible k l) (i : Fin μ.card) :
    ((colSuperstandard μ).initialDiagram i).IsHeckeAdmissible k l := by
  obtain ⟨b, rfl⟩ := (colSuperstandard μ).surjective i
  obtain ⟨hheight, hwidth⟩ := (YoungDiagram.isHeckeAdmissible_iff μ k l).mp hμ
  have hle := (colSuperstandard μ).initialDiagram_le (colSuperstandard μ b)
  refine (YoungDiagram.isHeckeAdmissible_iff _ k l).mpr
    ⟨(YoungDiagram.colLen_le_of_le hle 0).trans hheight, ?_⟩
  have hrow : b.val.1 < k :=
    (YoungDiagram.lt_colLen_zero_of_mem b.property).trans_le hheight
  have hbottom : ¬ k - 1 < b.val.1 := by omega
  rw [rowLen_initialDiagram_colSuperstandard b 0,
    rowLen_initialDiagram_colSuperstandard b (k - 1), ite_eq_right hbottom, add_zero]
  by_cases hc : b.val.2 < μ.rowLen (k - 1)
  · rw [min_eq_right hc.le]
    have hmin := min_le_right (μ.rowLen 0) b.val.2
    split_ifs <;> omega
  · rw [min_eq_left (by omega : μ.rowLen (k - 1) ≤ b.val.2)]
    have hfirst := YoungDiagram.rowLen_le_of_le hle 0
    rw [rowLen_initialDiagram_colSuperstandard b 0] at hfirst
    exact hfirst.trans hwidth

/-- The column-reading path is admissible exactly when its endpoint lies in the alcove. -/
@[simp]
theorem isHeckeAdmissible_colSuperstandard_iff (hkl : k < l) :
    (colSuperstandard μ).IsHeckeAdmissible k l ↔ μ.IsHeckeAdmissible k l :=
  ⟨fun hT => hT.1,
    fun hμ => ⟨hμ, isHeckeAdmissible_initialDiagram_colSuperstandard hkl hμ⟩⟩

/-- A Young diagram occurs as the endpoint of an alcove path exactly when it satisfies
the alcove inequalities. In particular every reduced admissible label occurs at its size. -/
theorem exists_isHeckeAdmissible_iff (hkl : k < l) :
    (∃ T : StandardYoungTableau μ, T.IsHeckeAdmissible k l) ↔ μ.IsHeckeAdmissible k l :=
  ⟨fun ⟨_, hT⟩ => hT.1,
    fun hμ => ⟨colSuperstandard μ, (isHeckeAdmissible_colSuperstandard_iff hkl).mpr hμ⟩⟩

/-! ### Contents along an admissible path -/

open YoungTableau

variable {T : StandardYoungTableau μ}

/-- The content of a label is the length of its row in the initial diagram before it, minus the
row: the label sits at the end of that row. -/
private theorem labelContent_eq_rowLen_initialDiagram (T : StandardYoungTableau μ)
    (i : Fin μ.card) :
    labelContent T.toTableau i =
      ((T.initialDiagram i).rowLen (rowIndex T.toTableau i) : ℤ) - rowIndex T.toTableau i := by
  have h : colIndex T.toTableau i = (T.initialDiagram i).rowLen (rowIndex T.toTableau i) :=
    (T.isAddable_initialDiagram i).snd_eq_rowLen
  rw [labelContent_eq_colIndex_sub_rowIndex, h]

/-- Placing a label lengthens its row of the initial diagram by one. -/
private theorem rowLen_initialDiagram_of_val_eq_succ (T : StandardYoungTableau μ)
    {i j : Fin μ.card} (hij : j.val = i.val + 1) (r : ℕ) :
    (T.initialDiagram j).rowLen r =
      (T.initialDiagram i).rowLen r + if rowIndex T.toTableau i = r then 1 else 0 := by
  obtain ⟨j, hj⟩ := j
  simp only at hij
  subst hij
  rw [← T.addCell_initialDiagram i hj, (T.isAddable_initialDiagram i).rowLen_addCell r]
  split_ifs <;> rfl

/-- Every label of a tableau whose shape has at most `k` rows lies in one of the first `k`
rows. -/
private theorem rowIndex_lt_of_isHeckeAdmissible (hT : T.IsHeckeAdmissible k l)
    (i : Fin μ.card) : rowIndex T.toTableau i < k :=
  (YoungDiagram.lt_colLen_zero_of_mem (rowIndex_colIndex_mem T.toTableau i)).trans_le hT.1.1

/-- Along an admissible path, the diagram reached after placing a label lies in the alcove. -/
private theorem IsHeckeAdmissible.addCell_initialDiagram (hT : T.IsHeckeAdmissible k l)
    (i : Fin μ.card) :
    (YoungDiagram.addCell (T.initialDiagram i)
      (rowIndex T.toTableau i, colIndex T.toTableau i)).IsHeckeAdmissible k l := by
  by_cases hi : i.val + 1 < μ.card
  · rw [T.addCell_initialDiagram i hi]
    exact hT.2 _
  · rw [T.addCell_initialDiagram_eq_of_last i (by omega)]
    exact hT.1

/-- **Contents of nearby labels on an admissible path.** For `k ≤ l` and `3 ≤ l`, two labels of
an admissible tableau that differ by at most two have contents less than `l` apart. These are the
differences whose `Q`-integers enter the seminormal form, so at a root of unity of order `l` they
stay invertible along an admissible path. -/
theorem IsHeckeAdmissible.abs_labelContent_sub_lt (hT : T.IsHeckeAdmissible k l) (hkl : k ≤ l)
    (hl : 3 ≤ l) {a b : Fin μ.card} (hab : a < b) (hba : (b : ℕ) ≤ a + 2) :
    |labelContent T.toTableau b - labelContent T.toTableau a| < l := by
  have hne := T.labelContent_ne_of_lt_of_le_add_two hab hba
  have hra := rowIndex_lt_of_isHeckeAdmissible hT a
  have hrb := rowIndex_lt_of_isHeckeAdmissible hT b
  have hDa := (hT.2 a).abs_rowLen_sub_sub_le hkl hra hrb
  rw [abs_le] at hDa
  rw [labelContent_eq_rowLen_initialDiagram T a, labelContent_eq_rowLen_initialDiagram T b] at hne ⊢
  have hab' := Fin.lt_def.mp hab
  rw [abs_lt]
  rcases (by omega : (b : ℕ) = a + 1 ∨ (b : ℕ) = a + 2) with hb | hb
  · -- consecutive labels: the label `b` extends the initial diagram of `a` by one cell
    rw [rowLen_initialDiagram_of_val_eq_succ T hb] at hne ⊢
    generalize rowIndex T.toTableau a = ra at *
    generalize rowIndex T.toTableau b = rb at *
    split_ifs at hne ⊢ <;> subst_vars <;> push_cast at hne ⊢ <;> constructor <;> omega
  · -- labels two apart: compare with the diagrams before `a` and after `b`
    obtain ⟨m, hma⟩ : ∃ m : Fin μ.card, m.val = a.val + 1 := ⟨⟨a.val + 1, by omega⟩, rfl⟩
    have hbm : b.val = m.val + 1 := by omega
    have hA := (hT.addCell_initialDiagram b).abs_rowLen_sub_sub_le hkl hra hrb
    rw [abs_le, (T.isAddable_initialDiagram b).rowLen_addCell,
      (T.isAddable_initialDiagram b).rowLen_addCell] at hA
    simp only [rowLen_initialDiagram_of_val_eq_succ T hbm,
      rowLen_initialDiagram_of_val_eq_succ T hma] at hA hne ⊢
    generalize rowIndex T.toTableau a = ra at *
    generalize rowIndex T.toTableau m = rm at *
    generalize rowIndex T.toTableau b = rb at *
    split_ifs at hA hne ⊢ <;> subst_vars <;> push_cast at hA hne ⊢ <;> constructor <;> omega

/-- Exchanging the labels `i` and `i + 1` changes only the initial diagram before `i + 1`. -/
private theorem initialDiagram_swap_of_ne (T : StandardYoungTableau μ) (i : ℕ)
    (hi : i + 1 < μ.card) (h : |axialDistance T.toTableau i hi| ≠ 1) {j : Fin μ.card}
    (hj : j.val ≠ i + 1) : (T.swap i hi h).initialDiagram j = T.initialDiagram j := by
  ext c
  simp only [YoungDiagram.mem_cells, mem_initialDiagram_iff_exists_lt, swap_apply]
  refine exists_congr fun hc => ?_
  generalize T ⟨c, hc⟩ = x
  rw [Equiv.swap_apply_def]
  split_ifs with h₁ h₂ <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

/-- **Exchanging labels along an admissible path.** For `k ≤ l`, exchanging the labels `i` and
`i + 1` of an admissible tableau gives an admissible tableau unless their axial distance is
`l - 1`. In that case `i` ends the last of the `k` rows and `i + 1` the first row, which already
reaches the width bound before `i` is placed. -/
theorem IsHeckeAdmissible.swap (hT : T.IsHeckeAdmissible k l) (hkl : k ≤ l) (i : ℕ)
    (hi : i + 1 < μ.card) (h : |axialDistance T.toTableau i hi| ≠ 1)
    (hd : axialDistance T.toTableau i hi ≠ l - 1) : (T.swap i hi h).IsHeckeAdmissible k l := by
  refine ⟨hT.1, fun j => ?_⟩
  by_cases hj : j.val = i + 1
  swap
  · rw [initialDiagram_swap_of_ne T i hi h hj]
    exact hT.2 j
  obtain ⟨a, ha⟩ : ∃ a : Fin μ.card, a.val = i := ⟨⟨i, by omega⟩, rfl⟩
  have hja : j.val = a.val + 1 := by omega
  -- before `i + 1`, the exchanged tableau has placed the cell of `i + 1` instead of that of `i`
  have hrow : ∀ r, ((T.swap i hi h).initialDiagram j).rowLen r =
      (T.initialDiagram a).rowLen r + if rowIndex T.toTableau j = r then 1 else 0 := by
    intro r
    rw [rowLen_initialDiagram_of_val_eq_succ _ hja,
      initialDiagram_swap_of_ne T i hi h (j := a) (by omega), toTableau_swap, rowIndex_relabel,
      Equiv.swap_inv, show (a : Fin μ.card) = ⟨i, by omega⟩ from Fin.ext ha,
      Equiv.swap_apply_left, show (⟨i + 1, hi⟩ : Fin μ.card) = j from Fin.ext hj.symm]
  refine ⟨(YoungDiagram.colLen_le_of_le (initialDiagram_le _ _) 0).trans hT.1.1, ?_⟩
  have hra := rowIndex_lt_of_isHeckeAdmissible hT a
  have hrb := rowIndex_lt_of_isHeckeAdmissible hT j
  have hD := (hT.2 a).2
  have hA := (hT.addCell_initialDiagram j).2
  rw [(T.isAddable_initialDiagram j).rowLen_addCell,
    (T.isAddable_initialDiagram j).rowLen_addCell, rowLen_initialDiagram_of_val_eq_succ T hja,
    rowLen_initialDiagram_of_val_eq_succ T hja] at hA
  have hda : axialDistance T.toTableau i hi =
      labelContent T.toTableau j - labelContent T.toTableau a := by
    rw [axialDistance_def, show (⟨i + 1, hi⟩ : Fin μ.card) = j from Fin.ext hj.symm,
      show (⟨i, by omega⟩ : Fin μ.card) = a from Fin.ext ha.symm]
  rw [hda, labelContent_eq_rowLen_initialDiagram T a, labelContent_eq_rowLen_initialDiagram T j,
    rowLen_initialDiagram_of_val_eq_succ T hja] at hd h
  rw [hrow, hrow]
  generalize rowIndex T.toTableau a = ra at *
  generalize rowIndex T.toTableau j = rb at *
  rw [ne_eq, abs_eq (zero_le_one' ℤ)] at h
  split_ifs at hA hd h ⊢ <;> subst_vars <;> push_cast at hA hd h ⊢ <;> omega

end TauCeti.StandardYoungTableau
