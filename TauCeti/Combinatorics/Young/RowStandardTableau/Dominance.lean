/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.RowStandardTableau.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Content
public import TauCeti.Combinatorics.Young.StandardTableau.Order
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Fin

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
* every standard tableau other than the row-reading one has two consecutive labels `k`, `k + 1`
  with `k + 1` in a higher row (`TauCeti.StandardYoungTableau.exists_rowIndex_succ_lt`), and
  exchanging them moves strictly up (`TauCeti.StandardYoungTableau.lt_swap_iff`);
* hence a property of standard tableaux holding at the row-reading tableau and passing down along
  these exchanges holds everywhere (`TauCeti.StandardYoungTableau.induction_swap`).

## Main definitions

* `TauCeti.YoungTableau.rowCount`: the number of labels below a cutoff in the first rows.
* `TauCeti.YoungTableau.TabloidDominates`: dominance of tableaux, through their tabloids.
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

namespace YoungTableau

/-! ### Counting the labels of a tableau by row -/

/-- The number of labels below `m` that the `μ`-tableau `t` places in one of its first `i + 1`
rows.  It depends on `t` only through the rows of its labels (`rowCount_congr`), that is, through
its tabloid. -/
def rowCount (t : YoungTableau μ) (m i : ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin μ.card ↦ (k : ℕ) < m ∧ rowIndex t k ≤ i).card

theorem rowCount_def (t : YoungTableau μ) (m i : ℕ) :
    rowCount t m i =
      (Finset.univ.filter fun k : Fin μ.card ↦ (k : ℕ) < m ∧ rowIndex t k ≤ i).card := by
  rw [rowCount]

theorem rowCount_congr {t u : YoungTableau μ} (h : rowIndex t = rowIndex u) (m i : ℕ) :
    rowCount t m i = rowCount u m i := by
  rw [rowCount, rowCount, h]

/-- Passing from the labels below `k` to the labels below `k + 1` adds the label `k` itself. -/
theorem rowCount_succ (t : YoungTableau μ) (k : Fin μ.card) (i : ℕ) :
    rowCount t ((k : ℕ) + 1) i = rowCount t (k : ℕ) i + if rowIndex t k ≤ i then 1 else 0 := by
  classical
  have hsingle : (if rowIndex t k ≤ i then 1 else 0) =
      ∑ x : Fin μ.card, if x = k then (if rowIndex t x ≤ i then 1 else 0) else 0 := by
    simp
  rw [rowCount, rowCount, Finset.card_filter, Finset.card_filter, hsingle,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases lt_trichotomy (x : ℕ) (k : ℕ) with h | h | h
  · have hx : x ≠ k := fun he ↦ absurd (congrArg Fin.val he) h.ne
    simp [h, Nat.lt_succ_of_lt h, hx]
  · have hx : x = k := Fin.ext h
    subst hx
    simp
  · have hx : x ≠ k := fun he ↦ absurd (congrArg Fin.val he) h.ne'
    simp [Nat.not_lt.mpr h.le, Nat.not_lt.mpr h, hx]

/-- **The counts determine the rows.**  A tableau puts a label in the first row for which the
count jumps. -/
theorem rowIndex_eq_of_rowCount_eq {t u : YoungTableau μ}
    (h : ∀ m ≤ μ.card, ∀ i < μ.colLen 0, rowCount t m i = rowCount u m i) :
    rowIndex t = rowIndex u := by
  funext k
  have key : ∀ i < μ.colLen 0, (rowIndex t k ≤ i ↔ rowIndex u k ≤ i) := by
    intro i hi
    have h1 := h ((k : ℕ) + 1) k.isLt i hi
    rw [rowCount_succ, rowCount_succ, h (k : ℕ) k.isLt.le i hi] at h1
    have h2 : (if rowIndex t k ≤ i then 1 else 0) = if rowIndex u k ≤ i then (1 : ℕ) else 0 :=
      Nat.add_left_cancel h1
    constructor
    · intro hp
      by_contra hq
      rw [ite_eq_left hp, ite_eq_right hq] at h2
      exact absurd h2 one_ne_zero
    · intro hq
      by_contra hp
      rw [ite_eq_right hp, ite_eq_left hq] at h2
      exact absurd h2 zero_ne_one
  exact le_antisymm ((key (rowIndex u k) (rowIndex_lt_colLen_zero u k)).mpr le_rfl)
    ((key (rowIndex t k) (rowIndex_lt_colLen_zero t k)).mp le_rfl)

/-! ### The dominance order on tabloids -/

/-- **The dominance order on tabloids.** The tabloid of `t` dominates the tabloid of `u` when, for
every `m` and `i`, the labels below `m` that `t` puts in its first `i + 1` rows are at least as
many as those that `u` does. -/
def TabloidDominates (t u : YoungTableau μ) : Prop :=
  ∀ m i : ℕ, rowCount u m i ≤ rowCount t m i

theorem tabloidDominates_iff {t u : YoungTableau μ} :
    TabloidDominates t u ↔ ∀ m i, rowCount u m i ≤ rowCount t m i := by
  rw [TabloidDominates]

theorem tabloidDominates_refl (t : YoungTableau μ) : TabloidDominates t t := fun _ _ ↦ le_rfl

theorem TabloidDominates.trans {t u v : YoungTableau μ} (h : TabloidDominates t u)
    (h' : TabloidDominates u v) : TabloidDominates t v := fun m i ↦ (h' m i).trans (h m i)

/-- At most `m` labels lie below `m`, and at most `μ₀ + ⋯ + μᵢ` lie in the first `i + 1` rows. -/
theorem rowCount_le_min (t : YoungTableau μ) (m i : ℕ) :
    rowCount t m i ≤ min m (μ.rowLens.take (i + 1)).sum := by
  rw [rowCount_def]
  refine le_min ?_ ?_
  · calc (univ.filter fun x : Fin μ.card => (x : ℕ) < m ∧ rowIndex t x ≤ i).card
        ≤ (univ.filter fun x : Fin μ.card => (x : ℕ) < m).card :=
          card_le_card fun x hx => by
            simp only [mem_filter, mem_univ, true_and] at hx ⊢
            exact hx.1
      _ ≤ m := Fin.card_filter_val_lt.trans_le (min_le_right _ _)
  · rw [← card_filter_rowIndex_lt t (i + 1)]
    exact card_le_card fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact Nat.lt_succ_of_le hx.2

/-- When the rows of the labels of `t` increase with the labels, the first `i + 1` rows of `t`
carry exactly the labels below `μ₀ + ⋯ + μᵢ`, so `t` has as many labels below `m` in its first
`i + 1` rows as possible. -/
theorem rowCount_eq_min_of_monotone {t : YoungTableau μ} (ht : Monotone (rowIndex t)) (m i : ℕ) :
    rowCount t m i = min m (μ.rowLens.take (i + 1)).sum := by
  have hcard := card_filter_rowIndex_lt t (i + 1)
  set N := (μ.rowLens.take (i + 1)).sum
  have hiff (x : Fin μ.card) : rowIndex t x < i + 1 ↔ (x : ℕ) < N := by
    constructor
    · -- every label up to `x` lies in the first `i + 1` rows
      intro hx
      have hsub : Iic x ⊆ univ.filter fun y => rowIndex t y < i + 1 := fun y hy =>
        mem_filter.mpr ⟨mem_univ _, (ht (mem_Iic.mp hy)).trans_lt hx⟩
      have := card_le_card hsub
      rw [Fin.card_Iic, hcard] at this
      omega
    · -- otherwise every label in the first `i + 1` rows is below `x`
      intro hx
      by_contra hr
      have hsub : (univ.filter fun y => rowIndex t y < i + 1) ⊆ Iio x := fun y hy => by
        rw [mem_filter] at hy
        exact mem_Iio.mpr (lt_of_not_ge fun hxy => hr ((ht hxy).trans_lt hy.2))
      have := card_le_card hsub
      rw [Fin.card_Iio, hcard] at this
      omega
  have hN : N ≤ μ.card := by
    rw [← hcard]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [rowCount_def, filter_congr fun x _ => and_congr_right' (Nat.lt_succ_iff.symm.trans (hiff x))]
  simp only [← lt_min_iff]
  rw [Fin.card_filter_val_lt]
  omega

/-- Relabelling by the transposition of `a` and `a + 1` does not change the counts below any
cutoff other than `a + 1`. -/
theorem rowCount_relabel_swap_of_ne (t : YoungTableau μ) {a : ℕ} (ha : a + 1 < μ.card) {m : ℕ}
    (hm : m ≠ a + 1) (i : ℕ) :
    rowCount (relabel (Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩) t) m i = rowCount t m i := by
  rw [rowCount_def, rowCount_def]
  refine card_equiv (Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩) fun x => ?_
  simp only [mem_filter, mem_univ, true_and, rowIndex_relabel, Equiv.swap_inv]
  refine and_congr_left' ?_
  rcases eq_or_ne x ⟨a, by omega⟩ with rfl | hx
  · rw [Equiv.swap_apply_left]
    simp only
    omega
  rcases eq_or_ne x ⟨a + 1, ha⟩ with rfl | hx'
  · rw [Equiv.swap_apply_right]
    simp only
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne hx hx']

/-- If the label `a` lies in a row weakly above the label `a + 1`, exchanging them does not
increase any row count: `t` dominates the exchanged tableau. -/
theorem tabloidDominates_relabel_swap (t : YoungTableau μ) {a : ℕ} (ha : a + 1 < μ.card)
    (h : rowIndex t ⟨a, by omega⟩ ≤ rowIndex t ⟨a + 1, ha⟩) :
    TabloidDominates t (relabel (Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩) t) := by
  refine tabloidDominates_iff.mpr fun m i => ?_
  rcases eq_or_ne m (a + 1) with rfl | hm
  · have h₁ := rowCount_succ (relabel (Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩) t) ⟨a, by omega⟩ i
    have h₂ := rowCount_succ t ⟨a, by omega⟩ i
    simp only [rowIndex_relabel, Equiv.swap_inv, Equiv.swap_apply_left] at h₁ h₂
    rw [h₁, h₂, rowCount_relabel_swap_of_ne t ha (by omega)]
    gcongr
    split_ifs <;> omega
  · exact (rowCount_relabel_swap_of_ne t ha hm i).le

end YoungTableau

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
  have hswap : (T.swap k hk h).swap k hk h' = T := toTableau_injective (by
    rw [toTableau_swap, toTableau_swap, relabel_relabel, Equiv.swap_mul_self, relabel_one])
  have := swap_lt_iff (T.swap k hk h) k hk h'
  rw [hswap] at this
  simpa only [toTableau_swap, rowIndex_relabel, Equiv.swap_inv, Equiv.swap_apply_left,
    Equiv.swap_apply_right] using this

/-- Every standard tableau other than the row-reading one has two consecutive labels `k` and
`k + 1` with `k + 1` in a higher row than `k`. -/
theorem exists_rowIndex_succ_lt {T : StandardYoungTableau μ} (hT : T ≠ rowSuperstandard μ) :
    ∃ (k : ℕ) (hk : k + 1 < μ.card),
      rowIndex T.toTableau ⟨k + 1, hk⟩ < rowIndex T.toTableau ⟨k, by omega⟩ := by
  by_contra! hle
  refine hT (rowIndex_injective μ (rowIndex_eq_of_rowCount_eq fun m _ i _ => ?_))
  have hmono : Monotone (rowIndex T.toTableau) := by
    rintro a ⟨b, hb⟩ hab
    induction b with
    | zero => rw [show a = ⟨0, hb⟩ from Fin.ext (Nat.le_zero.mp hab)]
    | succ b ih =>
      rcases (Fin.le_def.mp hab).lt_or_eq with hlt | heq
      · exact (ih (by omega) (Fin.le_def.mpr (by simp only at hlt ⊢; omega))).trans (hle b hb)
      · rw [show a = ⟨b + 1, hb⟩ from Fin.ext heq]
  rw [rowCount_eq_min_of_monotone hmono,
    rowCount_eq_min_of_monotone monotone_rowIndex_rowSuperstandard]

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
