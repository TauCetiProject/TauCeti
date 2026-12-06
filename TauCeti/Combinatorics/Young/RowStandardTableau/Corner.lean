/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.Combinatorics.Young.Corner
public import TauCeti.Combinatorics.Young.RowStandardTableau.Basic
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

/-!
# Corner extension of row-standard tableaux

Restoring a removable corner with the largest label identifies row-standard tableaux of the
smaller diagram with the tableaux of the original diagram carrying their largest label at
that corner. Unlike a standard tableau, a row-standard tableau need not have its largest
label at a removable corner. The equivalence here therefore concerns the specified fibre,
not a decomposition over all corners.

The old labels retain their rows. This is the combinatorial input to the corner embeddings
of integral Hecke Young permutation modules, whose generator matrices depend only on rows.

## References

* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti.RowStandardTableau

open YoungTableau

variable {μ : YoungDiagram} {c : ℕ × ℕ}

private noncomputable def extendTableau (hc : μ.IsCorner c)
    (t : RowStandardTableau (μ.erase c)) : YoungTableau μ :=
  (Equiv.optionSubtypeNe (⟨c, hc.mem⟩ : ↥μ.cells)).symm |>.trans
    (Equiv.optionCongr ((hc.eraseCellsEquiv).symm.trans t.toTableau)) |>.trans
      (finSuccEquivLast (n := (μ.erase c).card)).symm |>.trans (finCongr hc.card_erase)

private theorem extendTableau_apply_self (hc : μ.IsCorner c)
    (t : RowStandardTableau (μ.erase c)) :
    (extendTableau hc t ⟨c, hc.mem⟩).val = (μ.erase c).card := by
  simp [extendTableau, -Equiv.optionCongr_symm]

private theorem extendTableau_apply_ne (hc : μ.IsCorner c)
    (t : RowStandardTableau (μ.erase c)) (d : ↥μ.cells) (hd : d.val ≠ c) :
    (extendTableau hc t d).val =
      (t ⟨d.val, hc.mem_erase_iff.mpr ⟨d.property, hd⟩⟩).val := by
  have hdc : d ≠ (⟨c, hc.mem⟩ : ↥μ.cells) := fun h => hd (congrArg Subtype.val h)
  have he : (hc.eraseCellsEquiv).symm ⟨d, hdc⟩ =
      ⟨d.val, hc.mem_erase_iff.mpr ⟨d.property, hd⟩⟩ :=
    Subtype.ext (hc.eraseCellsEquiv_symm_apply_coe _)
  simp only [extendTableau, Equiv.trans_apply, Equiv.optionSubtypeNe_symm_of_ne hdc,
    Equiv.optionCongr_apply, Option.map_some, he, finSuccEquivLast_symm_some,
    finCongr_apply, Fin.val_cast, Fin.val_castSucc, toTableau_apply]

/-- Restore the corner `c` with the largest label, preserving every old entry. -/
noncomputable def extend (hc : μ.IsCorner c) (t : RowStandardTableau (μ.erase c)) :
    RowStandardTableau μ where
  toTableau := extendTableau hc t
  row_strict' {i j k} hj hk := by
    have hleft : (i, j) ≠ c := fun h => hc.right_notMem (by
      rw [← h]
      exact μ.up_left_mem le_rfl hj hk)
    by_cases hright : (i, k) = c
    · have he : (⟨(i, k), hk⟩ : ↥μ.cells) = ⟨c, hc.mem⟩ := Subtype.ext hright
      rw [Fin.lt_def, he, extendTableau_apply_self, extendTableau_apply_ne hc t _ hleft]
      exact (t _).isLt
    · rw [Fin.lt_def, extendTableau_apply_ne hc t _ hleft,
        extendTableau_apply_ne hc t _ hright]
      exact t.row_strict hj (hc.mem_erase_iff.mpr ⟨hk, hright⟩)

/-- The restored corner carries the new, largest label. -/
@[simp]
theorem extend_apply_self (hc : μ.IsCorner c) (t : RowStandardTableau (μ.erase c)) :
    (extend hc t ⟨c, hc.mem⟩).val = (μ.erase c).card :=
  extendTableau_apply_self hc t

/-- Away from the restored corner the entries are unchanged. -/
@[simp]
theorem extend_apply_val_of_ne (hc : μ.IsCorner c) (t : RowStandardTableau (μ.erase c))
    (d : ↥μ.cells) (hd : d.val ≠ c) :
    (extend hc t d).val = (t ⟨d.val, hc.mem_erase_iff.mpr ⟨d.property, hd⟩⟩).val :=
  extendTableau_apply_ne hc t d hd

/-- The inclusion of the old labels after restoring a corner. -/
@[simp]
theorem extend_apply (hc : μ.IsCorner c) (t : RowStandardTableau (μ.erase c))
    (d : ↥(μ.erase c).cells) :
    extend hc t ⟨d.val, YoungDiagram.mem_of_mem_erase d.property⟩ =
      Fin.cast hc.card_erase (t d).castSucc := by
  apply Fin.ext
  exact extend_apply_val_of_ne hc t _ (hc.mem_erase_iff.mp d.property).2

/-- Restoring a corner preserves the row of every old label. -/
@[simp]
theorem rowIndex_extend (hc : μ.IsCorner c) (t : RowStandardTableau (μ.erase c))
    (k : Fin (μ.erase c).card) :
    rowIndex (extend hc t).toTableau (Fin.cast hc.card_erase k.castSucc) =
      rowIndex t.toTableau k := by
  obtain ⟨d, rfl⟩ := t.surjective k
  rw [← extend_apply hc, ← toTableau_apply, rowIndex_apply, ← toTableau_apply, rowIndex_apply]

/-- The row occupied by the new largest label is the row of the restored corner. -/
@[simp]
theorem rowIndex_extend_last (hc : μ.IsCorner c) (t : RowStandardTableau (μ.erase c)) :
    rowIndex (extend hc t).toTableau
      (Fin.cast hc.card_erase (Fin.last (μ.erase c).card)) = c.1 := by
  have h : extend hc t ⟨c, hc.mem⟩ =
      Fin.cast hc.card_erase (Fin.last (μ.erase c).card) := Fin.ext (extend_apply_self hc t)
  rw [← h, ← toTableau_apply, rowIndex_apply]

private theorem restrict_lt (hc : μ.IsCorner c) (t : RowStandardTableau μ)
    (ht : (t ⟨c, hc.mem⟩).val = (μ.erase c).card) (d : ↥(μ.erase c).cells) :
    (t ⟨d.val, YoungDiagram.mem_of_mem_erase d.property⟩).val < (μ.erase c).card := by
  have hne : t ⟨d.val, YoungDiagram.mem_of_mem_erase d.property⟩ ≠ t ⟨c, hc.mem⟩ :=
    fun h => (hc.mem_erase_iff.mp d.property).2 (congrArg Subtype.val (t.injective h))
  have := (t ⟨d.val, YoungDiagram.mem_of_mem_erase d.property⟩).isLt
  have := hc.card_erase
  have := Fin.val_ne_of_ne hne
  omega

/-- Delete a corner carrying the largest label from a row-standard tableau. -/
noncomputable def restrict (hc : μ.IsCorner c) (t : RowStandardTableau μ)
    (ht : (t ⟨c, hc.mem⟩).val = (μ.erase c).card) : RowStandardTableau (μ.erase c) where
  toTableau := Equiv.ofBijective
    (fun d : ↥(μ.erase c).cells =>
      (⟨(t ⟨d.val, YoungDiagram.mem_of_mem_erase d.property⟩).val,
        restrict_lt hc t ht d⟩ : Fin (μ.erase c).card))
    (by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨?_, by simp⟩
      intro d e h
      have hv : (t ⟨d.val, YoungDiagram.mem_of_mem_erase d.property⟩).val =
          (t ⟨e.val, YoungDiagram.mem_of_mem_erase e.property⟩).val :=
        congrArg (fun z : Fin (μ.erase c).card => z.val) h
      have hd : (⟨d.val, YoungDiagram.mem_of_mem_erase d.property⟩ : ↥μ.cells) =
          ⟨e.val, YoungDiagram.mem_of_mem_erase e.property⟩ := t.injective (Fin.ext hv)
      exact Subtype.ext (congrArg (fun x : ↥μ.cells => x.val) hd))
  row_strict' h hd := t.row_strict h (YoungDiagram.mem_of_mem_erase hd)

/-- Deleting the largest corner label leaves every remaining entry unchanged. -/
@[simp]
theorem restrict_apply_val (hc : μ.IsCorner c) (t : RowStandardTableau μ)
    (ht : (t ⟨c, hc.mem⟩).val = (μ.erase c).card) (d : ↥(μ.erase c).cells) :
    (restrict hc t ht d).val = (t ⟨d.val, YoungDiagram.mem_of_mem_erase d.property⟩).val :=
  (rfl)

/-- Deletion undoes corner extension. -/
@[simp]
theorem restrict_extend (hc : μ.IsCorner c) (t : RowStandardTableau (μ.erase c)) :
    restrict hc (extend hc t) (extend_apply_self hc t) = t := by
  apply ext
  intro d
  apply Fin.ext
  simp only [restrict_apply_val, extend_apply, Fin.val_cast, Fin.val_castSucc]

/-- Corner extension undoes deletion in the fibre carrying the largest label. -/
@[simp]
theorem extend_restrict (hc : μ.IsCorner c) (t : RowStandardTableau μ)
    (ht : (t ⟨c, hc.mem⟩).val = (μ.erase c).card) : extend hc (restrict hc t ht) = t := by
  apply ext
  intro d
  apply Fin.ext
  by_cases hd : d.val = c
  · have he : d = ⟨c, hc.mem⟩ := Subtype.ext hd
    rw [he, extend_apply_self, ht]
  · rw [extend_apply_val_of_ne hc _ d hd, restrict_apply_val]

/-- Corner deletion identifies the specified largest-label fibre with the smaller tableaux. -/
noncomputable def cornerFiberEquiv (hc : μ.IsCorner c) :
    {t : RowStandardTableau μ // (t ⟨c, hc.mem⟩).val = (μ.erase c).card} ≃
      RowStandardTableau (μ.erase c) where
  toFun t := restrict hc t.val t.property
  invFun t := ⟨extend hc t, extend_apply_self hc t⟩
  left_inv t := Subtype.ext (extend_restrict hc t.val t.property)
  right_inv t := restrict_extend hc t

/-- The corner correspondence deletes the specified largest label. -/
@[simp]
theorem cornerFiberEquiv_apply (hc : μ.IsCorner c)
    (t : {t : RowStandardTableau μ // (t ⟨c, hc.mem⟩).val = (μ.erase c).card}) :
    cornerFiberEquiv hc t = restrict hc t.val t.property :=
  (rfl)

/-- The inverse correspondence restores the corner with the largest label. -/
@[simp]
theorem cornerFiberEquiv_symm_apply (hc : μ.IsCorner c) (t : RowStandardTableau (μ.erase c)) :
    (cornerFiberEquiv hc).symm t = ⟨extend hc t, extend_apply_self hc t⟩ :=
  (rfl)

/-- Corner extension is injective. -/
theorem extend_injective (hc : μ.IsCorner c) : Function.Injective (extend hc) :=
  fun _ _ h => (cornerFiberEquiv hc).symm.injective (Subtype.ext h)

/-- The image consists exactly of the tableaux with their largest label at the corner. -/
theorem mem_range_extend_iff (hc : μ.IsCorner c) (t : RowStandardTableau μ) :
    t ∈ Set.range (extend hc) ↔ (t ⟨c, hc.mem⟩).val = (μ.erase c).card := by
  constructor
  · rintro ⟨s, rfl⟩
    exact extend_apply_self hc s
  · intro ht
    exact ⟨restrict hc t ht, extend_restrict hc t ht⟩

/-- Extension commutes with every adjacent transposition of the old labels. -/
theorem extend_transposition_smul (hc : μ.IsCorner c) (t : RowStandardTableau (μ.erase c))
    (i : Fin ((μ.erase c).card - 1)) :
    extend hc (BraidGroup.transposition i • t) =
      BraidGroup.transposition (n := μ.card)
        (Fin.castLE (Nat.pred_le_pred (Nat.le_of_succ_le hc.card_erase.le)) i) • extend hc t := by
  apply rowIndex_injective
  funext k
  obtain ⟨k, rfl⟩ := (finCongr hc.card_erase).surjective k
  induction k using Fin.lastCases with
  | last =>
    have hfix : BraidGroup.transposition (n := μ.card)
        (Fin.castLE (Nat.pred_le_pred (Nat.le_of_succ_le hc.card_erase.le)) i)
        (Fin.cast hc.card_erase (Fin.last (μ.erase c).card)) =
        Fin.cast hc.card_erase (Fin.last (μ.erase c).card) := by
      apply Fin.ext
      simp only [BraidGroup.val_transposition_apply, Fin.val_cast, Fin.val_last, Fin.val_castLE]
      have := i.isLt
      split_ifs <;> omega
    simp only [finCongr_apply, rowIndex_smul, Equiv.Perm.inv_def,
      BraidGroup.symm_transposition, hfix,
      rowIndex_extend_last]
  | cast k =>
    have htrans : BraidGroup.transposition (n := μ.card)
        (Fin.castLE (Nat.pred_le_pred (Nat.le_of_succ_le hc.card_erase.le)) i)
        (Fin.cast hc.card_erase k.castSucc) =
        Fin.cast hc.card_erase (BraidGroup.transposition i k).castSucc := by
      apply Fin.ext
      simp only [BraidGroup.val_transposition_apply, Fin.val_cast, Fin.val_castSucc,
        Fin.val_castLE]
    simp only [finCongr_apply, rowIndex_smul, Equiv.Perm.inv_def,
      BraidGroup.symm_transposition, htrans,
      rowIndex_extend]

/-- **The row-reading tableau ends in the last row.** Restoring a corner `c` of the last row of
`μ` with the largest label extends the row-reading tableau of `μ.erase c` to the row-reading
tableau of `μ`. -/
theorem extend_rowSuperstandard (hc : μ.IsCorner c) (hlast : μ.colLen 0 = c.1 + 1) :
    extend hc (rowSuperstandard (μ.erase c)) = rowSuperstandard μ := by
  -- Away from `c`, the rows above a cell have the same lengths in `μ` and in `μ.erase c`.
  have hoff (d : ↥μ.cells) (hd : d.val ≠ c) :
      extend hc (rowSuperstandard (μ.erase c)) d = rowSuperstandard μ d := by
    have hrow : d.val.1 < c.1 + 1 := by
      rw [← hlast, ← YoungDiagram.mem_iff_lt_colLen]
      exact μ.up_left_mem le_rfl (Nat.zero_le _) d.property
    apply Fin.ext
    rw [extend_apply_val_of_ne hc _ d hd, rowSuperstandard_apply_val, rowSuperstandard_apply_val,
      YoungDiagram.readingIndex_def, YoungDiagram.readingIndex_def]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.mp hi
    rw [hc.rowLen_erase, ite_eq_right_iff]
    omega
  -- At `c` both tableaux carry the one label missing from the other cells.
  refine ext fun d ↦ ?_
  by_cases hd : d.val = c
  · obtain ⟨e, he⟩ := (rowSuperstandard μ).surjective (extend hc (rowSuperstandard (μ.erase c)) d)
    by_cases hed : e = d
    · rw [← he, hed]
    · refine absurd ((extend hc (rowSuperstandard (μ.erase c))).injective ?_) hed
      rw [hoff e fun h ↦ hed (Subtype.ext (h.trans hd.symm)), he]
  · exact hoff d hd

end TauCeti.RowStandardTableau
