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

For `k ≤ l`, the shifted row lengths of an alcove diagram at row indices `r, r' < k` lie
within `l - 1` of each other
(`YoungDiagram.IsHeckeAdmissible.abs_rowLen_sub_sub_le`). Along an admissible path with `3 ≤ l`,
labels at most two apart therefore have contents less than `l` apart
(`TauCeti.StandardYoungTableau.IsHeckeAdmissible.abs_labelContent_sub_lt`), and exchanging the
labels `i` and `i + 1`, when the exchanged tableau is standard (`|d| ≠ 1` for axial distance
`d`), keeps the path admissible unless their axial distance is `l - 1`
(`TauCeti.StandardYoungTableau.IsHeckeAdmissible.swap`). These are the facts that Wenzl's
seminormal representations on alcove paths use.

## References

* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988),
  349–383, Section 2, for the admissible Young paths.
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
`r < k` lie within `l - 1` of each other. These are the contents of the positions
immediately after those rows; such positions need not be addable cells. -/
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

/-- A nontrivial admissible path passes through the one-cell diagram, forcing either one
row or a strictly positive alcove width. -/
private theorem IsHeckeAdmissible.one_or_lt (hT : T.IsHeckeAdmissible k l)
    (hn : 1 < μ.card) : k = 1 ∨ k < l := by
  let D := T.initialDiagram ⟨1, hn⟩
  have hc : D.card = 1 := T.card_initialDiagram _
  have hcol : D.colLen 0 ≤ 1 := by
    rw [← hc, YoungDiagram.colLen_eq_card, YoungDiagram.card, YoungDiagram.col]
    exact Finset.card_filter_le _ _
  have hrow : D.rowLen 0 = 1 := by
    rw [← YoungDiagram.card_eq_rowLen_of_colLen_le_one hcol, hc]
  have hD : D.IsHeckeAdmissible k l := hT.2 ⟨1, hn⟩
  by_cases hk : k ≤ 1
  · have hheight := hD.1
    have hpos : 0 < D.colLen 0 := by
      rw [← YoungDiagram.rowLen_pos_iff]
      omega
    exact Or.inl (by omega)
  · have hz : D.rowLen (k - 1) = 0 :=
      YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)
    have hw := hD.2
    rw [hrow, hz] at hw
    exact Or.inr (by omega)

/-- **Contents of nearby labels on an admissible path.** For `3 ≤ l`, two labels of
an admissible tableau that differ by at most two have contents less than `l` apart. These are the
differences whose `Q`-integers enter the seminormal form, so at a root of unity of order `l` they
stay invertible along an admissible path. -/
theorem IsHeckeAdmissible.abs_labelContent_sub_lt (hT : T.IsHeckeAdmissible k l)
    (hl : 3 ≤ l) {a b : Fin μ.card} (hab : a < b) (hba : (b : ℕ) ≤ a + 2) :
    |labelContent T.toTableau b - labelContent T.toTableau a| < l := by
  have hkl : k ≤ l := by
    rcases hT.one_or_lt (by omega) with hk | hk <;> omega
  have hra := rowIndex_lt_of_isHeckeAdmissible hT a
  have hrb := rowIndex_lt_of_isHeckeAdmissible hT b
  have hDa := (hT.2 a).abs_rowLen_sub_sub_le hkl hra hrb
  rw [abs_le] at hDa
  rw [T.labelContent_eq_rowLen_initialDiagram_sub_rowIndex a,
    T.labelContent_eq_rowLen_initialDiagram_sub_rowIndex b] at ⊢
  rw [abs_lt]
  rcases (by omega : (b : ℕ) = a + 1 ∨ (b : ℕ) = a + 2) with hb | hb
  · -- consecutive labels: the label `b` extends the initial diagram of `a` by one cell
    rw [T.rowLen_initialDiagram_of_val_eq_succ hb] at ⊢
    generalize rowIndex T.toTableau a = ra at *
    generalize rowIndex T.toTableau b = rb at *
    split_ifs at ⊢ <;> subst_vars <;> push_cast at ⊢ <;> constructor <;> omega
  · -- labels two apart: compare with the diagrams before `a` and after `b`
    obtain ⟨m, hma⟩ : ∃ m : Fin μ.card, m.val = a.val + 1 := ⟨⟨a.val + 1, by omega⟩, rfl⟩
    have hbm : b.val = m.val + 1 := by omega
    have hA := (hT.addCell_initialDiagram b).abs_rowLen_sub_sub_le hkl hra hrb
    rw [abs_le, (T.isAddable_initialDiagram b).rowLen_addCell,
      (T.isAddable_initialDiagram b).rowLen_addCell] at hA
    simp only [T.rowLen_initialDiagram_of_val_eq_succ hbm,
      T.rowLen_initialDiagram_of_val_eq_succ hma] at hA ⊢
    generalize rowIndex T.toTableau a = ra at *
    generalize rowIndex T.toTableau m = rm at *
    generalize rowIndex T.toTableau b = rb at *
    split_ifs at hA ⊢ <;> subst_vars <;> push_cast at hA ⊢ <;> constructor <;> omega

/-- **Exchanging labels along an admissible path.** Exchanging the labels `i` and
`i + 1` of an admissible tableau, when the exchanged tableau is standard (`|d| ≠ 1` for axial
distance `d`), gives an admissible tableau unless their axial distance is `l - 1`. In that case
`i` ends the last of the `k` rows and `i + 1` the first row, which already
reaches the width bound before `i` is placed. -/
theorem IsHeckeAdmissible.swap (hT : T.IsHeckeAdmissible k l) (i : ℕ)
    (hi : i + 1 < μ.card) (h : |axialDistance T.toTableau i hi| ≠ 1)
    (hd : axialDistance T.toTableau i hi ≠ l - 1) : (T.swap i hi h).IsHeckeAdmissible k l := by
  have hkl : k ≤ l := by
    rcases hT.one_or_lt (by omega) with hk | hk
    · have ha := rowIndex_lt_of_isHeckeAdmissible hT ⟨i, by omega⟩
      have hb := rowIndex_lt_of_isHeckeAdmissible hT ⟨i + 1, hi⟩
      have hd₁ := (T.axialDistance_eq_one_iff i hi).mpr (by omega)
      exact (h (by rw [hd₁, abs_one])).elim
    · omega
  refine ⟨hT.1, fun j => ?_⟩
  by_cases hj : j.val = i + 1
  swap
  · rw [T.initialDiagram_swap_of_ne i hi h hj]
    exact hT.2 j
  obtain rfl : j = ⟨i + 1, hi⟩ := Fin.ext hj
  set a : Fin μ.card := ⟨i, by omega⟩
  have hja : (⟨i + 1, hi⟩ : Fin μ.card).val = a.val + 1 := rfl
  -- before `i + 1`, the exchanged tableau has placed the cell of `i + 1` instead of that of `i`
  have hrow : ∀ r, ((T.swap i hi h).initialDiagram ⟨i + 1, hi⟩).rowLen r =
      (T.initialDiagram a).rowLen r + if rowIndex T.toTableau ⟨i + 1, hi⟩ = r then 1 else 0 := by
    intro r
    rw [(T.swap i hi h).rowLen_initialDiagram_of_val_eq_succ hja,
      T.initialDiagram_swap_of_ne i hi h (j := a) (by simp [a])]
    simp only [a, toTableau_swap, rowIndex_relabel, Equiv.swap_inv, Equiv.swap_apply_left]
  refine ⟨(YoungDiagram.colLen_le_of_le (initialDiagram_le _ _) 0).trans hT.1.1, ?_⟩
  have hD := (hT.2 a).2
  have hA := (hT.addCell_initialDiagram ⟨i + 1, hi⟩).2
  rw [(T.isAddable_initialDiagram _).rowLen_addCell,
    (T.isAddable_initialDiagram _).rowLen_addCell, T.rowLen_initialDiagram_of_val_eq_succ hja,
    T.rowLen_initialDiagram_of_val_eq_succ hja] at hA
  have hda : axialDistance T.toTableau i hi =
      labelContent T.toTableau ⟨i + 1, hi⟩ - labelContent T.toTableau a :=
    axialDistance_def _ _ _
  rw [hda, T.labelContent_eq_rowLen_initialDiagram_sub_rowIndex,
    T.labelContent_eq_rowLen_initialDiagram_sub_rowIndex,
    T.rowLen_initialDiagram_of_val_eq_succ hja] at hd
  rw [hrow, hrow]
  generalize rowIndex T.toTableau a = ra at *
  generalize rowIndex T.toTableau ⟨i + 1, hi⟩ = rb at *
  split_ifs at hA hd ⊢ <;> subst_vars <;> push_cast at hA hd ⊢ <;> omega

/-- Exchanging consecutive labels of an admissible path preserves admissibility exactly when
the axial distance avoids the upper alcove boundary. -/
@[simp]
theorem IsHeckeAdmissible.isHeckeAdmissible_swap_iff (hT : T.IsHeckeAdmissible k l)
    (i : ℕ) (hi : i + 1 < μ.card) (h : |axialDistance T.toTableau i hi| ≠ 1) :
    (T.swap i hi h).IsHeckeAdmissible k l ↔ axialDistance T.toTableau i hi ≠ l - 1 := by
  refine ⟨fun hs hd => ?_, hT.swap i hi h⟩
  have hl : 2 < l := by
    have h₀ := T.axialDistance_ne_zero i hi
    rw [hd] at h h₀
    rw [ne_eq, abs_eq zero_le_one] at h
    omega
  have hra := rowIndex_lt_of_isHeckeAdmissible hT ⟨i, by omega⟩
  have hrb := rowIndex_lt_of_isHeckeAdmissible hT ⟨i + 1, hi⟩
  have hkl : k ≤ l := by
    rcases hT.one_or_lt (by omega) with hk | hk <;> omega
  set a : Fin μ.card := ⟨i, by omega⟩
  have hja : (⟨i + 1, hi⟩ : Fin μ.card).val = a.val + 1 := rfl
  have hrow : ∀ r, ((T.swap i hi h).initialDiagram ⟨i + 1, hi⟩).rowLen r =
      (T.initialDiagram a).rowLen r + if rowIndex T.toTableau ⟨i + 1, hi⟩ = r then 1 else 0 := by
    intro r
    rw [(T.swap i hi h).rowLen_initialDiagram_of_val_eq_succ hja,
      T.initialDiagram_swap_of_ne i hi h (j := a) (by simp [a])]
    simp only [a, toTableau_swap, rowIndex_relabel, Equiv.swap_inv, Equiv.swap_apply_left]
  have hwidth := (hs.2 ⟨i + 1, hi⟩).2
  rw [hrow, hrow] at hwidth
  have htop := (T.initialDiagram a).rowLen_anti 0
    (rowIndex T.toTableau ⟨i + 1, hi⟩) (Nat.zero_le _)
  have hbottom := (T.initialDiagram a).rowLen_anti (rowIndex T.toTableau a)
    (k - 1) (by omega)
  have hda : axialDistance T.toTableau i hi =
      labelContent T.toTableau ⟨i + 1, hi⟩ - labelContent T.toTableau a :=
    axialDistance_def _ _ _
  rw [hda, T.labelContent_eq_rowLen_initialDiagram_sub_rowIndex,
    T.labelContent_eq_rowLen_initialDiagram_sub_rowIndex,
    T.rowLen_initialDiagram_of_val_eq_succ hja] at hd
  generalize rowIndex T.toTableau a = ra at *
  generalize rowIndex T.toTableau ⟨i + 1, hi⟩ = rb at *
  split_ifs at hd hwidth <;> subst_vars <;> push_cast at hd <;> omega

end TauCeti.StandardYoungTableau
