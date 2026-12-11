/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.RowStandardTableau.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Content
public import TauCeti.Combinatorics.Young.StandardTableau.Order
import Mathlib.Order.SuccPred.Fin
import Mathlib.Order.SuccPred.LinearLocallyFinite
import Mathlib.Order.SuccPred.Nat

/-!
# The dominance order on tableaux

For a `μ`-tableau `t`, let `rowCount t m i` be the number of labels below `m` lying in the first
`i + 1` rows of `t` (`TauCeti.YoungTableau.rowCount`). The tableau `t` **dominates** a tableau `u`
of the same shape (`TauCeti.YoungTableau.TabloidDominates t u`) when
`rowCount u m i ≤ rowCount t m i` for every `m` and `i`: for every `m`, the composition formed by
the numbers of labels below `m` in the rows of `t` dominates the one for `u`. This depends only on
the rows of the labels, that is, on the tabloids of `t` and `u`.

A row-standard tableau is determined by the rows of its labels, and these are recovered from the
counts (`TauCeti.YoungTableau.rowIndex_eq_of_rowCount_eq`), so dominance is a partial order on
row-standard tableaux and on standard tableaux. It is oriented as the dominance order on
partitions `TauCeti.DominanceOrder`: `s ≤ t` means that `t` dominates `s`. For a standard tableau
`T` and a cutoff `m < |μ|`, the numbers of labels below `m` in the rows of `T` are the row lengths
of the diagram `T↓m` of those labels
(`TauCeti.StandardYoungTableau.rowCount_eq_sum_take_rowLens_initialDiagram`), so on standard
tableaux this is the dominance order of Murphy and Mathas, in which `S ⊴ T` when
`Shape(S↓m) ⊴ Shape(T↓m)` for all `m`.

This order indexes the triangularity of Murphy's basis of the type-`A` Hecke algebras: by Murphy's
theorem, the Jucys–Murphy elements act on the basis vector of a standard tableau `S` by a scalar
plus a combination of basis vectors of tableaux strictly above `S`, which is the triangularity
hypothesis of `TauCeti.CellularBasis.IsJucysMurphyFamily`. That theorem is proved by induction from
the row-reading tableau along exchanges of consecutive labels, and this file supplies the
combinatorics of that induction:

* the row-reading tableau is the greatest standard and the greatest row-standard tableau
  (`TauCeti.StandardYoungTableau.le_rowSuperstandard`,
  `TauCeti.RowStandardTableau.le_rowSuperstandard`);
* exchanging the labels `k` and `k + 1` of a standard tableau moves strictly down exactly when
  `k` lies in a higher row than `k + 1` (`TauCeti.StandardYoungTableau.swap_lt_iff`), and
  likewise for row-standard tableaux (`TauCeti.RowStandardTableau.swap_smul_lt_of_rowIndex_lt`);
* every row-standard, and so every standard, tableau other than the row-reading one has two
  consecutive labels `k`, `k + 1` with `k + 1` in a higher row
  (`TauCeti.RowStandardTableau.exists_rowIndex_succ_lt`,
  `TauCeti.StandardYoungTableau.exists_rowIndex_succ_lt`), and exchanging them moves strictly up
  (`TauCeti.StandardYoungTableau.lt_swap_iff`);
* hence a property of standard tableaux holding at the row-reading tableau and passing down along
  these exchanges holds everywhere (`TauCeti.StandardYoungTableau.induction_swap`).

The counts `TauCeti.YoungTableau.rowCount` and the dominance `TauCeti.YoungTableau.TabloidDominates`
of arbitrary tableaux are defined in `TauCeti.Combinatorics.Young.Tableau`.

## Main definitions

* The `PartialOrder` instances on `TauCeti.RowStandardTableau μ` and on
  `TauCeti.StandardYoungTableau μ`: the dominance order.

## References

* G. D. James, *The Representation Theory of the Symmetric Groups*, Lecture Notes in Math. 682,
  Springer (1978), Section 3.
* G. E. Murphy, *The representations of Hecke algebras of type `A_n`*, J. Algebra 173 (1995),
  97–121.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti

open Finset

variable {μ : YoungDiagram}

open YoungTableau

namespace RowStandardTableau

/-- The **dominance order** on row-standard tableaux: `s ≤ t` when `t` dominates `s`, that is,
when for every `m` and `i` the tableau `t` has at least as many labels below `m` in its first
`i + 1` rows as `s`. -/
instance : PartialOrder (RowStandardTableau μ) where
  le s t := TabloidDominates t.toTableau s.toTableau
  le_refl t := tabloidDominates_refl t.toTableau
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
  le_antisymm s t h₁ h₂ := rowIndex_injective <|
    rowIndex_eq_of_rowCount_eq fun m _ i _ =>
      (tabloidDominates_iff.mp h₁ m i).antisymm (tabloidDominates_iff.mp h₂ m i)

theorem le_iff_tabloidDominates {s t : RowStandardTableau μ} :
    s ≤ t ↔ TabloidDominates t.toTableau s.toTableau :=
  Iff.rfl

/-- The row-reading tableau is the greatest row-standard tableau. -/
theorem le_rowSuperstandard (t : RowStandardTableau μ) : t ≤ rowSuperstandard μ := by
  refine le_iff_tabloidDominates.mpr <| tabloidDominates_iff.mpr fun m i => ?_
  rw [rowSuperstandard_toTableau,
    rowCount_eq_min_of_monotone StandardYoungTableau.monotone_rowIndex_rowSuperstandard]
  exact rowCount_le_min t.toTableau m i

/-- Exchanging the labels `a` and `a + 1` of a row-standard tableau with `a` in a higher row than
`a + 1` gives a strictly smaller row-standard tableau. -/
theorem swap_smul_lt_of_rowIndex_lt (t : RowStandardTableau μ) {a : ℕ} (ha : a + 1 < μ.card)
    (h : rowIndex t.toTableau ⟨a, by omega⟩ < rowIndex t.toTableau ⟨a + 1, ha⟩) :
    Equiv.swap (⟨a, by omega⟩ : Fin μ.card) ⟨a + 1, ha⟩ • t < t := by
  refine lt_of_le_of_ne (le_iff_tabloidDominates.mpr (tabloidDominates_iff.mpr fun m i => ?_))
    fun he => ?_
  · rw [rowCount_congr (u := relabel (Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩) t.toTableau)
      (funext fun x => by simp only [rowIndex_smul, rowIndex_relabel])]
    exact tabloidDominates_iff.mp (tabloidDominates_relabel_swap t.toTableau ha h.le) m i
  · have := congrArg (fun u : RowStandardTableau μ => rowIndex u.toTableau ⟨a, by omega⟩) he
    simp only [rowIndex_smul, Equiv.swap_inv, Equiv.swap_apply_left] at this
    omega

/-- Exchanging the labels `a` and `a + 1` of a row-standard tableau with `a + 1` in a higher row
than `a` gives a strictly larger row-standard tableau. -/
theorem lt_swap_smul_of_rowIndex_lt (t : RowStandardTableau μ) {a : ℕ} (ha : a + 1 < μ.card)
    (h : rowIndex t.toTableau ⟨a + 1, ha⟩ < rowIndex t.toTableau ⟨a, by omega⟩) :
    t < Equiv.swap (⟨a, by omega⟩ : Fin μ.card) ⟨a + 1, ha⟩ • t := by
  have := swap_smul_lt_of_rowIndex_lt (Equiv.swap (⟨a, by omega⟩ : Fin μ.card) ⟨a + 1, ha⟩ • t) ha
    (by simpa only [rowIndex_smul, Equiv.swap_inv, Equiv.swap_apply_left,
      Equiv.swap_apply_right] using h)
  rwa [smul_smul, Equiv.swap_mul_self, one_smul] at this

/-- Every row-standard tableau other than the row-reading one has two consecutive labels `k` and
`k + 1` with `k + 1` in a higher row than `k`. -/
theorem exists_rowIndex_succ_lt {t : RowStandardTableau μ} (ht : t ≠ rowSuperstandard μ) :
    ∃ (k : ℕ) (hk : k + 1 < μ.card),
      rowIndex t.toTableau ⟨k + 1, hk⟩ < rowIndex t.toTableau ⟨k, by omega⟩ := by
  by_contra! hle
  refine ht (rowIndex_injective ?_)
  dsimp only
  rw [rowSuperstandard_toTableau]
  refine rowIndex_eq_of_monotone (monotone_of_le_succ fun a ha => ?_)
    StandardYoungTableau.monotone_rowIndex_rowSuperstandard
  -- the successor of a label that is not the last is the next label
  have hsucc : (a : ℕ) + 1 = Order.succ a :=
    Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp (Order.covBy_succ_of_not_isMax ha))
  have hlt : (a : ℕ) + 1 < μ.card := hsucc ▸ (Order.succ a).isLt
  rw [show Order.succ a = ⟨a + 1, hlt⟩ from Fin.ext hsucc.symm]
  exact hle a hlt

end RowStandardTableau

namespace StandardYoungTableau

/-- The **dominance order** on standard tableaux, restricted from row-standard tableaux: `S ≤ T`
when `T` dominates `S`. -/
instance : PartialOrder (StandardYoungTableau μ) :=
  PartialOrder.lift toRowStandard toRowStandard_injective

@[simp]
theorem toRowStandard_le_toRowStandard {S T : StandardYoungTableau μ} :
    S.toRowStandard ≤ T.toRowStandard ↔ S ≤ T :=
  Iff.rfl

@[simp]
theorem toRowStandard_lt_toRowStandard {S T : StandardYoungTableau μ} :
    S.toRowStandard < T.toRowStandard ↔ S < T :=
  Iff.rfl

theorem le_iff_tabloidDominates {S T : StandardYoungTableau μ} :
    S ≤ T ↔ TabloidDominates T.toTableau S.toTableau := by
  rw [← toRowStandard_le_toRowStandard, RowStandardTableau.le_iff_tabloidDominates,
    toRowStandard_toTableau, toRowStandard_toTableau]

/-- Below a cutoff `m < |μ|`, the row counts of a standard tableau are the partial sums of the row
lengths of the diagram of its labels below `m`, so the dominance order compares these diagrams
for every cutoff. -/
theorem rowCount_eq_sum_take_rowLens_initialDiagram (T : StandardYoungTableau μ) (m : Fin μ.card)
    (i : ℕ) : rowCount T.toTableau m i = ((T.initialDiagram m).rowLens.take (i + 1)).sum := by
  rw [YoungDiagram.sum_take_rowLens_eq_card_filter_fst, rowCount_def]
  refine card_bij (fun x _ => (rowIndex T.toTableau x, colIndex T.toTableau x))
    (fun x hx => ?_) (fun x _ y _ h => rowIndex_colIndex_injective T.toTableau h) fun c hc => ?_
  · rw [mem_filter] at hx ⊢
    exact ⟨(YoungDiagram.mem_cells _).mpr (mem_initialDiagram.mpr ⟨x, hx.2.1, rfl⟩),
      Nat.lt_succ_of_le hx.2.2⟩
  · rw [mem_filter, YoungDiagram.mem_cells, mem_initialDiagram] at hc
    obtain ⟨⟨j, hj, rfl⟩, hr⟩ := hc
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj, Nat.le_of_lt_succ hr⟩, rfl⟩

/-- The row-reading tableau is the greatest standard tableau. -/
theorem le_rowSuperstandard (T : StandardYoungTableau μ) : T ≤ rowSuperstandard μ := by
  rw [← toRowStandard_le_toRowStandard, toRowStandard_rowSuperstandard]
  exact T.toRowStandard.le_rowSuperstandard

/-- Exchanging labels of a standard tableau exchanges them in the underlying row-standard
tableau. -/
@[simp]
theorem toRowStandard_swap (T : StandardYoungTableau μ) (k : ℕ) (hk : k + 1 < μ.card) (h) :
    (T.swap k hk h).toRowStandard =
      Equiv.swap (⟨k, by omega⟩ : Fin μ.card) ⟨k + 1, hk⟩ • T.toRowStandard := by
  refine RowStandardTableau.rowIndex_injective (funext fun x => ?_)
  simp only [toRowStandard_toTableau, toTableau_swap, rowIndex_relabel,
    RowStandardTableau.rowIndex_smul]

/-- Two consecutive labels of a standard tableau with the larger in a higher row lie neither in
one row nor in one column, so they can be exchanged. -/
theorem abs_axialDistance_ne_one_of_rowIndex_lt (T : StandardYoungTableau μ) {k : ℕ}
    (hk : k + 1 < μ.card)
    (h : rowIndex T.toTableau ⟨k + 1, hk⟩ < rowIndex T.toTableau ⟨k, by omega⟩) :
    |axialDistance T.toTableau k hk| ≠ 1 := by
  rw [ne_eq, abs_eq zero_le_one, not_or, T.axialDistance_eq_one_iff,
    T.axialDistance_eq_neg_one_iff]
  refine ⟨h.ne, fun hcol => ?_⟩
  have := (T.lt_iff_rowIndex_lt hcol.symm).mp (Fin.mk_lt_mk.mpr (Nat.lt_add_one k))
  omega

/-- If `k + 1` lies in a higher row than `k`, it also lies to the right of `k`, so their axial
distance exceeds one. -/
theorem one_lt_axialDistance_of_rowIndex_lt (T : StandardYoungTableau μ) {k : ℕ}
    (hk : k + 1 < μ.card)
    (hr : rowIndex T.toTableau ⟨k + 1, hk⟩ < rowIndex T.toTableau ⟨k, by omega⟩) :
    1 < axialDistance T.toTableau k hk := by
  rw [axialDistance_def, labelContent_eq_colIndex_sub_rowIndex,
    labelContent_eq_colIndex_sub_rowIndex]
  set a : Fin μ.card := ⟨k + 1, hk⟩
  set b : Fin μ.card := ⟨k, by omega⟩
  have hc : colIndex T.toTableau b < colIndex T.toTableau a := by
    by_contra! h
    have hne : T.toTableau.symm a ≠ T.toTableau.symm b :=
      fun he ↦ hr.ne (by simpa only [rowIndex_def] using congrArg (fun c ↦ c.val.1) he)
    have hlt := T.apply_lt_apply_of_le (by simpa only [rowIndex_def] using hr.le)
      (by simpa only [colIndex_def] using h) hne
    have hab : a < b := by simpa only [← toTableau_apply, Equiv.apply_symm_apply] using hlt
    exact (Fin.mk_lt_mk.mpr (Nat.lt_add_one k)).not_gt hab
  omega

/-- Exchanging the labels `k` and `k + 1` of a standard tableau gives a strictly smaller standard
tableau exactly when `k` lies in a higher row than `k + 1`. -/
theorem swap_lt_iff (T : StandardYoungTableau μ) (k : ℕ) (hk : k + 1 < μ.card) (h) :
    T.swap k hk h < T ↔
      rowIndex T.toTableau ⟨k, by omega⟩ < rowIndex T.toTableau ⟨k + 1, hk⟩ := by
  rw [← toRowStandard_lt_toRowStandard, toRowStandard_swap]
  refine ⟨fun hlt => ?_, fun hrow => T.toRowStandard.swap_smul_lt_of_rowIndex_lt hk
    (by rwa [toRowStandard_toTableau])⟩
  have hne : rowIndex T.toTableau ⟨k + 1, hk⟩ ≠ rowIndex T.toTableau ⟨k, by omega⟩ := fun he =>
    h (by rw [(T.axialDistance_eq_one_iff k hk).mpr he, abs_one])
  refine (lt_or_gt_of_ne hne).resolve_left fun hgt => ?_
  exact lt_asymm hlt (T.toRowStandard.lt_swap_smul_of_rowIndex_lt hk
    (by rwa [toRowStandard_toTableau]))

/-- Exchanging the labels `k` and `k + 1` of a standard tableau gives a strictly larger standard
tableau exactly when `k + 1` lies in a higher row than `k`. -/
theorem lt_swap_iff (T : StandardYoungTableau μ) (k : ℕ) (hk : k + 1 < μ.card) (h) :
    T < T.swap k hk h ↔
      rowIndex T.toTableau ⟨k + 1, hk⟩ < rowIndex T.toTableau ⟨k, by omega⟩ := by
  have h' : |axialDistance (T.swap k hk h).toTableau k hk| ≠ 1 := by
    rwa [toTableau_swap, axialDistance_relabel_swap, abs_neg]
  have := swap_lt_iff (T.swap k hk h) k hk h'
  rw [swap_swap] at this
  simpa only [toTableau_swap, rowIndex_relabel, Equiv.swap_inv, Equiv.swap_apply_left,
    Equiv.swap_apply_right] using this

/-- Every standard tableau other than the row-reading one has two consecutive labels `k` and
`k + 1` with `k + 1` in a higher row than `k`. -/
theorem exists_rowIndex_succ_lt {T : StandardYoungTableau μ} (hT : T ≠ rowSuperstandard μ) :
    ∃ (k : ℕ) (hk : k + 1 < μ.card),
      rowIndex T.toTableau ⟨k + 1, hk⟩ < rowIndex T.toTableau ⟨k, by omega⟩ := by
  rw [← toRowStandard_toTableau]
  refine RowStandardTableau.exists_rowIndex_succ_lt fun he => hT (toRowStandard_injective ?_)
  rw [he, toRowStandard_rowSuperstandard]

/-- **Induction along exchanges of consecutive labels.** A property of standard tableaux that holds
at the row-reading tableau, and holds at `T` whenever it holds at the larger tableau obtained by
exchanging two consecutive labels `k` and `k + 1` of `T` with `k + 1` in a higher row, holds at
every standard tableau. -/
theorem induction_swap {P : StandardYoungTableau μ → Prop} (top : P (rowSuperstandard μ))
    (swap : ∀ (T : StandardYoungTableau μ) (k : ℕ) (hk : k + 1 < μ.card)
      (h : rowIndex T.toTableau ⟨k + 1, hk⟩ < rowIndex T.toTableau ⟨k, by omega⟩),
      P (T.swap k hk (T.abs_axialDistance_ne_one_of_rowIndex_lt hk h)) → P T)
    (T : StandardYoungTableau μ) : P T := by
  have : WellFoundedGT (StandardYoungTableau μ) := Finite.to_wellFoundedGT
  induction T using WellFoundedGT.induction with
  | _ T ih =>
    by_cases hT : T = rowSuperstandard μ
    · exact hT ▸ top
    obtain ⟨k, hk, h⟩ := exists_rowIndex_succ_lt hT
    exact swap T k hk h (ih _ ((T.lt_swap_iff k hk _).mpr h))

end StandardYoungTableau

end TauCeti
