/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Cover
public import TauCeti.Order.Grade

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.SuccPred.Nat
import TauCeti.Order.Monotone.Basic

/-!
# Young's lattice in an `m × n` box

`TauCeti.YoungBox m n` is Young's lattice `L(m, n)`: the partitions with at most `m` parts, each
at most `n`, ordered by containment of their Young diagrams. A partition is recorded by its
antitone sequence of parts `λ : Fin m → Fin (n + 1)` (`λ 0 ≥ λ 1 ≥ ⋯`, padded with zeros), and
containment of diagrams is the pointwise order. This model is a finite type with the pointwise
order on the nose, its rows are indexed by `Fin m`, and its grade, the number of boxes, is the
plain sum `∑ r, λ r`. (The diagrams below `YoungDiagram.rect m n` are the same partitions seen as
`YoungDiagram`s, which are ungraded and have unboundedly many rows.)

Row `r` is *addable* when `λ r < n` and every earlier row is strictly longer; then *adding a box
in row `r`*, which replaces `λ r` by `λ r + 1`, gives a partition in `L(m, n)`. Dually, row `r` is
*removable* when `λ r > 0` and every later row is strictly shorter; then *removing a box from row
`r`* replaces `λ r` by `λ r - 1`. The covering relation of `L(m, n)` is exactly "add one box",
equivalently "remove one box", so `L(m, n)` is graded by its number of boxes, and its total rank is
`m * n`. (A box here is a single cell of the Young diagram, hence the names `addCell` and
`removeCell`, as for `YoungDiagram.addCell`.)

These are the combinatorial facts about `L(m, n)` that the linear-algebraic proof of the
unimodality of the Gaussian coefficients works with: explicit raising and lowering operators on
`L(m, n)` act along its covers, by adding and removing single boxes.

## Main definitions

* `TauCeti.YoungBox m n`: Young's lattice `L(m, n)`, with its `Fintype`, `DistribLattice`,
  `BoundedOrder` and `GradeMinOrder ℕ` instances; the grade is the number of boxes.
* `TauCeti.YoungBox.IsAddable`, `TauCeti.YoungBox.addCell`: addable rows, and adding a box.
* `TauCeti.YoungBox.IsRemovable`, `TauCeti.YoungBox.removeCell`: removable rows, and removing a
  box.

## Main results

* `TauCeti.YoungBox.isAddable_succ_iff`, `TauCeti.YoungBox.isRemovable_castSucc_iff`: a strict
  drop between consecutive rows characterizes both addition below and removal above.
* `TauCeti.YoungBox.isAddable_zero_iff`, `TauCeti.YoungBox.isRemovable_last_iff`: the first row
  is addable exactly when it is not full, and the last is removable exactly when it is nonempty.
* `TauCeti.YoungBox.covBy_iff_exists_addCell`: `λ ⋖ μ` exactly when `μ` is `λ` with one box added.
* `TauCeti.YoungBox.covBy_iff_exists_removeCell`: `λ ⋖ μ` exactly when `λ` is `μ` with one box
  removed.
* `TauCeti.YoungBox.coe_covBy_coe`: covers in `L(m, n)` are covers of the underlying sequences.
* `TauCeti.YoungBox.grade_eq_sum`, `TauCeti.YoungBox.grade_le`, `TauCeti.YoungBox.grade_top`: the
  grade of `λ` is `∑ r, λ r`; it is at most `m * n`, the grade of the full box.
* `TauCeti.YoungBox.oneRowOrderIso`, `TauCeti.YoungBox.oneColumnOrderIso`: `L(1, n)` and `L(m, 1)`
  are the chains `Fin (n + 1)` and `Fin (m + 1)`.

## References

* R. P. Stanley, *Algebraic Combinatorics: Walks, Trees, Tableaux, and More*, Springer, 2013,
  Chapter 6 (Young diagrams and q-binomial coefficients); Proposition 6.2 for the total rank.
-/

public section

open Finset Function

namespace TauCeti

/-- **Young's lattice** `L(m, n)`: the partitions with at most `m` parts, each at most `n`, as
antitone sequences of parts `λ : Fin m → Fin (n + 1)`, ordered pointwise (containment of Young
diagrams). It is an `abbrev`, so the order, decidable equality and finiteness of the subtype are
inherited. -/
abbrev YoungBox (m n : ℕ) : Type := {l : Fin m → Fin (n + 1) // Antitone l}

namespace YoungBox

variable {m n : ℕ}

/-- Young's lattice is a distributive lattice: the pointwise maximum and minimum of two
antitone sequences are antitone (union and intersection of Young diagrams). -/
instance : DistribLattice (YoungBox m n) :=
  Subtype.distribLattice (fun _ _ hs ht ↦ hs.sup ht) (fun _ _ hs ht ↦ hs.inf ht)

/-- The bottom of `L(m, n)` is the empty partition and its top is the full `m × n` box. -/
instance : BoundedOrder (YoungBox m n) :=
  Subtype.boundedOrder antitone_const antitone_const

@[simp]
theorem bot_apply (r : Fin m) : (⊥ : YoungBox m n).val r = 0 := (rfl)

@[simp]
theorem top_apply (r : Fin m) : (⊤ : YoungBox m n).val r = Fin.last n := (rfl)

@[simp]
theorem inf_apply (x y : YoungBox m n) (r : Fin m) :
    (x ⊓ y).val r = x.val r ⊓ y.val r := (rfl)

@[simp]
theorem sup_apply (x y : YoungBox m n) (r : Fin m) :
    (x ⊔ y).val r = x.val r ⊔ y.val r := (rfl)

/-! ### Adding and removing a box -/

/-- Row `r` of `l` is *addable* if a box can be added to it inside the `m × n` box: `l r < n`,
and every earlier row is strictly longer than row `r`. -/
def IsAddable (l : YoungBox m n) (r : Fin m) : Prop :=
  (l.val r : ℕ) < n ∧ ∀ s < r, l.val r < l.val s

theorem isAddable_iff {l : YoungBox m n} {r : Fin m} :
    l.IsAddable r ↔ (l.val r : ℕ) < n ∧ ∀ s < r, l.val r < l.val s := Iff.rfl

instance (l : YoungBox m n) (r : Fin m) : Decidable (l.IsAddable r) :=
  decidable_of_iff' _ isAddable_iff

/-- Row `r` of `l` is *removable* if a box can be removed from it: `l r > 0`, and every later row
is strictly shorter than row `r`. -/
def IsRemovable (l : YoungBox m n) (r : Fin m) : Prop :=
  0 < (l.val r : ℕ) ∧ ∀ s, r < s → l.val s < l.val r

theorem isRemovable_iff {l : YoungBox m n} {r : Fin m} :
    l.IsRemovable r ↔ 0 < (l.val r : ℕ) ∧ ∀ s, r < s → l.val s < l.val r := Iff.rfl

instance (l : YoungBox m n) (r : Fin m) : Decidable (l.IsRemovable r) :=
  decidable_of_iff' _ isRemovable_iff

/-- The first row is addable exactly when it has room for another box. -/
@[simp]
theorem isAddable_zero_iff (l : YoungBox (m + 1) n) :
    l.IsAddable 0 ↔ (l.val 0 : ℕ) < n := by
  simp [isAddable_iff]

/-- A row below the first is addable exactly when it is shorter than its predecessor. -/
@[simp]
theorem isAddable_succ_iff (l : YoungBox (m + 1) n) (i : Fin m) :
    l.IsAddable i.succ ↔ l.val i.succ < l.val i.castSucc := by
  rw [isAddable_iff]
  exact ⟨fun h ↦ h.2 _ i.castSucc_lt_succ, fun h ↦
    ⟨(Fin.lt_def.mp h).trans_le (l.val i.castSucc).is_le,
      fun _ hj ↦ h.trans_le (l.property (Fin.le_castSucc_iff.mpr hj))⟩⟩

/-- A row above the last is removable exactly when it is longer than its successor. -/
@[simp]
theorem isRemovable_castSucc_iff (l : YoungBox (m + 1) n) (i : Fin m) :
    l.IsRemovable i.castSucc ↔ l.val i.succ < l.val i.castSucc := by
  rw [isRemovable_iff]
  exact ⟨fun h ↦ h.2 _ i.castSucc_lt_succ, fun h ↦
    ⟨Nat.zero_lt_of_lt (Fin.lt_def.mp h),
      fun _ hj ↦ (l.property (Fin.castSucc_lt_iff_succ_le.mp hj)).trans_lt h⟩⟩

/-- The last row is removable exactly when it is nonempty. -/
@[simp]
theorem isRemovable_last_iff (l : YoungBox (m + 1) n) :
    l.IsRemovable (Fin.last m) ↔ 0 < (l.val (Fin.last m) : ℕ) := by
  simp [isRemovable_iff, not_lt.mpr (Fin.le_last _)]

/-- Add a box to the addable row `r` of `l`: the part `l r` becomes `l r + 1`. -/
def addCell (l : YoungBox m n) (r : Fin m) (h : l.IsAddable r) : YoungBox m n :=
  ⟨update l.val r ⟨l.val r + 1, Nat.succ_lt_succ h.1⟩, l.property.update
    (fun s hs ↦ Fin.le_def.2 (h.2 s hs)) fun _ ht ↦ Fin.le_def.2
      (Nat.le_succ_of_le (Fin.le_def.1 (l.property ht.le)))⟩

/-- Remove a box from the removable row `r` of `l`: the part `l r` becomes `l r - 1`. -/
def removeCell (l : YoungBox m n) (r : Fin m) (h : l.IsRemovable r) : YoungBox m n :=
  ⟨update l.val r ⟨l.val r - 1, by omega⟩, l.property.update
    (fun s hs ↦ Fin.le_def.2 ((Nat.sub_le _ 1).trans (Fin.le_def.1 (l.property hs.le))))
    fun t ht ↦ Fin.le_def.2 (Nat.le_sub_one_of_lt (h.2 t ht))⟩

variable {l μ : YoungBox m n} {r s : Fin m}

@[simp]
theorem addCell_apply_self (h : l.IsAddable r) : ((l.addCell r h).val r : ℕ) = l.val r + 1 := by
  simp [addCell]

@[simp]
theorem addCell_apply_of_ne (h : l.IsAddable r) (hs : s ≠ r) :
    (l.addCell r h).val s = l.val s := by
  simp [addCell, hs]

@[simp]
theorem removeCell_apply_self (h : l.IsRemovable r) :
    ((l.removeCell r h).val r : ℕ) = l.val r - 1 := by
  simp [removeCell]

@[simp]
theorem removeCell_apply_of_ne (h : l.IsRemovable r) (hs : s ≠ r) :
    (l.removeCell r h).val s = l.val s := by
  simp [removeCell, hs]

/-- After adding a box to row `r`, that box can be removed again. -/
theorem isRemovable_addCell (h : l.IsAddable r) : (l.addCell r h).IsRemovable r := by
  refine ⟨by simp, fun s hs ↦ ?_⟩
  rw [addCell_apply_of_ne h hs.ne', Fin.lt_def, addCell_apply_self]
  exact Nat.lt_succ_of_le (l.property hs.le)

/-- After removing a box from row `r`, that box can be added again. -/
theorem isAddable_removeCell (h : l.IsRemovable r) : (l.removeCell r h).IsAddable r := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [removeCell_apply_self]
    have := (l.val r).isLt
    have := h.1
    omega
  rw [removeCell_apply_of_ne h hs.ne, Fin.lt_def, removeCell_apply_self]
  have := Fin.le_def.1 (l.property hs.le)
  have := h.1
  omega

@[simp]
theorem removeCell_addCell (h : l.IsAddable r) :
    (l.addCell r h).removeCell r (isRemovable_addCell h) = l := by
  refine Subtype.ext (funext fun s ↦ Fin.ext ?_)
  rcases eq_or_ne s r with rfl | hs
  · simp
  · simp [hs]

@[simp]
theorem addCell_removeCell (h : l.IsRemovable r) :
    (l.removeCell r h).addCell r (isAddable_removeCell h) = l := by
  refine Subtype.ext (funext fun s ↦ Fin.ext ?_)
  rcases eq_or_ne s r with rfl | hs
  · simp only [addCell_apply_self, removeCell_apply_self]
    have := h.1
    omega
  · simp [hs]

/-- Adding a box to two different rows gives two different partitions. -/
theorem addCell_inj {h : l.IsAddable r} {h' : l.IsAddable s} :
    l.addCell r h = l.addCell s h' ↔ r = s := by
  refine ⟨fun he ↦ by_contra fun hrs ↦ ?_, fun hrs ↦ by subst hrs; rfl⟩
  have := congrArg (fun l : YoungBox m n ↦ (l.val r : ℕ)) he
  simp [addCell_apply_of_ne h' hrs] at this

/-- Removing a box from two different rows gives two different partitions. -/
theorem removeCell_inj {h : l.IsRemovable r} {h' : l.IsRemovable s} :
    l.removeCell r h = l.removeCell s h' ↔ r = s := by
  refine ⟨fun he ↦ by_contra fun hrs ↦ ?_, fun hrs ↦ by subst hrs; rfl⟩
  have := congrArg (fun l : YoungBox m n ↦ (l.val r : ℕ)) he
  simp only [removeCell_apply_self, removeCell_apply_of_ne h' hrs] at this
  have := h.1
  omega

/-! ### Covers -/

/-- Adding a box gives a cover of the underlying sequences of parts. -/
theorem coe_covBy_coe_addCell (h : l.IsAddable r) : l.val ⋖ (l.addCell r h).val := by
  refine Pi.covBy_iff.2 ⟨r, ?_, fun s hs ↦ (addCell_apply_of_ne h hs).symm⟩
  rw [Fin.covBy_iff, addCell_apply_self]
  exact Order.covBy_add_one _

/-- Below any strictly larger partition there is a box that can be added: add it to the first row
in which the two partitions differ. -/
theorem exists_addCell_le_of_lt (hlμ : l < μ) : ∃ r h, l.addCell r h ≤ μ := by
  classical
  have hne : ∃ r, l.val r < μ.val r := (Pi.lt_def.1 (Subtype.coe_lt_coe.2 hlμ)).2
  let r := Finset.min' {r | l.val r < μ.val r} (by simpa [Finset.Nonempty] using hne)
  have hr : l.val r < μ.val r := by simpa using Finset.min'_mem {r | l.val r < μ.val r} _
  have hmin (s : Fin m) (hs : s < r) : l.val s = μ.val s :=
    le_antisymm (hlμ.le s) (not_lt.1 fun h ↦ hs.not_ge (Finset.min'_le _ _ (by simpa using h)))
  have hadd : l.IsAddable r := by
    refine ⟨?_, fun s hs ↦ ?_⟩
    · have := (μ.val r).isLt
      rw [Fin.lt_def] at hr
      omega
    · rw [hmin s hs]
      exact hr.trans_le (μ.property hs.le)
  refine ⟨r, hadd, fun s ↦ ?_⟩
  rcases eq_or_ne s r with rfl | hs
  · rw [Fin.le_def, addCell_apply_self]
    exact hr
  · rw [addCell_apply_of_ne hadd hs]
    exact hlμ.le s

/-- Above any strictly smaller partition there is a box that can be removed: remove it from the
last row in which the two partitions differ. -/
theorem exists_le_removeCell_of_lt (hlμ : l < μ) : ∃ r h, l ≤ μ.removeCell r h := by
  classical
  have hne : ∃ r, l.val r < μ.val r := (Pi.lt_def.1 (Subtype.coe_lt_coe.2 hlμ)).2
  let r := Finset.max' {r | l.val r < μ.val r} (by simpa [Finset.Nonempty] using hne)
  have hr : l.val r < μ.val r := by simpa using Finset.max'_mem {r | l.val r < μ.val r} _
  have hmax (s : Fin m) (hs : r < s) : l.val s = μ.val s :=
    le_antisymm (hlμ.le s) (not_lt.1 fun h ↦ hs.not_ge (Finset.le_max' _ _ (by simpa using h)))
  have hrem : μ.IsRemovable r := by
    refine ⟨?_, fun s hs ↦ ?_⟩
    · rw [Fin.lt_def] at hr
      omega
    · rw [← hmax s hs]
      exact (l.property hs.le).trans_lt hr
  refine ⟨r, hrem, fun s ↦ ?_⟩
  rcases eq_or_ne s r with rfl | hs
  · rw [Fin.le_def, removeCell_apply_self]
    rw [Fin.lt_def] at hr
    omega
  · rw [removeCell_apply_of_ne hrem hs]
    exact hlμ.le s

/-- Adding a box gives a cover. -/
theorem covBy_addCell (h : l.IsAddable r) : l ⋖ l.addCell r h :=
  CovBy.of_image (OrderEmbedding.subtype _) (coe_covBy_coe_addCell h)

/-- Removing a box gives a partition covered by the original one. -/
theorem removeCell_covBy (h : l.IsRemovable r) : l.removeCell r h ⋖ l := by
  simpa using covBy_addCell (isAddable_removeCell h)

/-- **The covers of Young's lattice**: `μ` covers `λ` exactly when `μ` is `λ` with one box
added. -/
theorem covBy_iff_exists_addCell : l ⋖ μ ↔ ∃ r h, l.addCell r h = μ := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hr, he⟩ ↦ he ▸ covBy_addCell hr⟩
  obtain ⟨r, hr, hle⟩ := exists_addCell_le_of_lt h.lt
  obtain he | he := h.eq_or_eq (covBy_addCell hr).le hle
  · exact absurd he (covBy_addCell hr).lt.ne'
  · exact ⟨r, hr, he⟩

/-- **The covers of Young's lattice, from above**: `μ` covers `λ` exactly when `λ` is `μ` with one
box removed. -/
theorem covBy_iff_exists_removeCell : l ⋖ μ ↔ ∃ r h, μ.removeCell r h = l := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hr, he⟩ ↦ he ▸ removeCell_covBy hr⟩
  obtain ⟨r, hr, hle⟩ := exists_le_removeCell_of_lt h.lt
  obtain he | he := h.eq_or_eq hle (removeCell_covBy hr).le
  · exact ⟨r, hr, he⟩
  · exact absurd he (removeCell_covBy hr).lt.ne

/-- Covers in `L(m, n)` are exactly covers of the underlying sequences of parts. -/
@[simp]
theorem coe_covBy_coe : l.val ⋖ μ.val ↔ l ⋖ μ := by
  refine ⟨fun h ↦ CovBy.of_image (OrderEmbedding.subtype _) h, fun h ↦ ?_⟩
  obtain ⟨r, hr, rfl⟩ := covBy_iff_exists_addCell.1 h
  exact coe_covBy_coe_addCell hr

/-! ### The grading -/

/-- Young's lattice is graded by the number of boxes, `∑ r, λ r`; the empty partition has grade
`0`. -/
instance : GradeMinOrder ℕ (YoungBox m n) where
  grade l := grade ℕ l.val
  grade_strictMono _ _ h := grade_strictMono (Subtype.coe_lt_coe.2 h)
  covBy_grade _ _ h := (coe_covBy_coe.2 h).grade ℕ
  isMin_grade l hl := by
    rw [hl.eq_bot]
    exact isMin_iff_eq_bot.2 (by simp)

/-- The grade of a partition in `L(m, n)` is the grade of its sequence of parts in the pointwise
order. -/
theorem grade_val (l : YoungBox m n) : grade ℕ l = grade ℕ l.val := rfl

/-- The grade of a partition in `L(m, n)` is its number of boxes, the sum of its parts. -/
@[simp]
theorem grade_eq_sum (l : YoungBox m n) : grade ℕ l = ∑ r, (l.val r : ℕ) := by
  rw [grade_val, TauCeti.grade_piFin]

/-- Adding a box raises the grade by one. -/
theorem grade_addCell (h : l.IsAddable r) : grade ℕ (l.addCell r h) = grade ℕ l + 1 :=
  (covBy_addCell h).grade_eq_add_one

/-- Removing a box lowers the grade by one. -/
theorem grade_removeCell (h : l.IsRemovable r) : grade ℕ (l.removeCell r h) + 1 = grade ℕ l :=
  (removeCell_covBy h).grade_eq_add_one.symm

/-- Every partition in `L(m, n)` has at most `m * n` boxes. -/
theorem grade_le (l : YoungBox m n) : grade ℕ l ≤ m * n := by
  simpa using TauCeti.grade_piFin_le (t := fun _ ↦ n) l.val

/-- The full `m × n` box has `m * n` boxes, so `m * n` is the total rank of `L(m, n)`. -/
theorem grade_top : grade ℕ (⊤ : YoungBox m n) = m * n := by
  simp

/-! ### One row and one column -/

/-- `L(1, n)`, the partitions with at most one part, is the chain `Fin (n + 1)`: a partition is
its unique part. -/
def oneRowOrderIso (n : ℕ) : YoungBox 1 n ≃o Fin (n + 1) where
  toFun l := l.val 0
  invFun i := ⟨fun _ ↦ i, antitone_const⟩
  left_inv l := by
    ext r : 2
    rw [Subsingleton.elim r 0]
  right_inv _ := rfl
  map_rel_iff' {l μ} := by
    refine ⟨fun h r ↦ ?_, fun h ↦ h 0⟩
    rw [Subsingleton.elim r 0]
    exact h

@[simp]
theorem oneRowOrderIso_apply (l : YoungBox 1 n) : oneRowOrderIso n l = l.val 0 := (rfl)

@[simp]
theorem oneRowOrderIso_symm_apply_apply (i : Fin (n + 1)) (r : Fin 1) :
    ((oneRowOrderIso n).symm i).val r = i := (rfl)

/-- Two partitions with parts at most `1` are comparable. -/
private theorem le_total_one (l μ : YoungBox m 1) : l ≤ μ ∨ μ ≤ l := by
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  obtain ⟨r, hr⟩ : ∃ r, μ.val r < l.val r := by
    by_contra! hge
    exact h hge
  intro s
  have hμs := (μ.val s).isLt
  have hlr := (l.val r).isLt
  rw [Fin.lt_def] at hr
  rw [Fin.le_def]
  rcases le_total s r with hs | hs
  · have := Fin.le_def.1 (l.property hs)
    omega
  · have := Fin.le_def.1 (μ.property hs)
    omega

/-- The partition in `L(m, 1)` with `k` parts equal to `1`. -/
private def column (k : Fin (m + 1)) : YoungBox m 1 :=
  ⟨fun r ↦ if (r : ℕ) < k then 1 else 0, fun s t hst ↦ by
    rw [Fin.le_def] at hst
    dsimp only
    split_ifs <;> first | exact le_rfl | exact Fin.zero_le _ | omega⟩

/-- The number of boxes of a partition in `L(m, 1)`, as an element of `Fin (m + 1)`. -/
private def boxCount (l : YoungBox m 1) : Fin (m + 1) :=
  ⟨grade ℕ l, Nat.lt_succ_of_le (by simpa using grade_le l)⟩

private theorem val_boxCount (l : YoungBox m 1) : (boxCount l : ℕ) = grade ℕ l := rfl

private theorem grade_column (k : Fin (m + 1)) : grade ℕ (column k) = k := by
  simp only [grade_eq_sum, column, apply_ite Fin.val, Fin.val_one, Fin.val_zero,
    Finset.sum_boole, Nat.cast_id, Fin.card_filter_val_lt]
  exact min_eq_right (Nat.le_of_lt_succ k.isLt)

/-- `L(m, 1)`, the partitions with parts at most `1`, is the chain `Fin (m + 1)`: a partition is
its number of boxes. -/
def oneColumnOrderIso (m : ℕ) : YoungBox m 1 ≃o Fin (m + 1) where
  toFun := boxCount
  invFun := column
  left_inv l := by
    have hg : grade ℕ (column (boxCount l)) = grade ℕ l := grade_column _
    rcases le_total_one l (column (boxCount l)) with h | h
    · exact (eq_of_le_of_not_lt h fun hlt ↦ (grade_strictMono hlt).ne hg.symm).symm
    · exact eq_of_le_of_not_lt h fun hlt ↦ (grade_strictMono hlt).ne hg
  right_inv k := Fin.ext (grade_column k)
  map_rel_iff' {l μ} := by
    simp only [Equiv.coe_fn_mk, Fin.le_def, val_boxCount]
    refine ⟨fun h ↦ ?_, fun h ↦ grade_mono h⟩
    rcases le_total_one l μ with h' | h'
    · exact h'
    · rcases h'.lt_or_eq with h' | rfl
      · exact absurd (grade_strictMono h') (not_lt.2 h)
      · exact le_rfl

@[simp]
theorem oneColumnOrderIso_apply_val (l : YoungBox m 1) :
    (oneColumnOrderIso m l : ℕ) = grade ℕ l := (rfl)

@[simp]
theorem oneColumnOrderIso_symm_apply_apply (k : Fin (m + 1)) (r : Fin m) :
    ((oneColumnOrderIso m).symm k).val r = if (r : ℕ) < k then 1 else 0 := (rfl)

end YoungBox

end TauCeti
