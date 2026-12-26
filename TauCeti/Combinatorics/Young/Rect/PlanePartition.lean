/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Rect.Basic

/-!
# Plane partitions in a box and rectangular semistandard tableaux

A plane partition in the `a × b × c` box is a function `π : Fin a × Fin b → Fin (c + 1)` that is
weakly decreasing in each argument, that is, antitone for the componentwise order: a stack of unit
cubes in the box, `π (i, j)` cubes high over the square `(i, j)`. Its size `|π| = ∑ π (i, j)` is the
number of cubes.

Turning `π` by a half turn and adding `i` to every entry of row `i` makes its rows weakly increasing
and its columns strictly increasing. This identifies the plane partitions in the `a × b × c` box
with the semistandard tableaux of the rectangular shape `YoungDiagram.rect a b` written in the
alphabet `{0, …, a + c - 1}`, the entry at `(i, j)` being `π (a - 1 - i, b - 1 - j) + i`. The
entries of the tableau of `π` add up to `|π| + ∑_((i, j) ∈ rect a b) i`, which makes the
principal specialization of the Schur polynomial of the rectangle equal to
`q ^ (∑_((i, j) ∈ rect a b) i)` times the generating function of the plane partitions by size.

## Main definitions

* `TauCeti.BoxPlanePartition a b c`: the plane partitions in the `a × b × c` box.
* `TauCeti.BoxPlanePartition.compl`: the complement of a plane partition in its box.
* `TauCeti.BoundedSSYT.boxPlanePartitionEquiv a b c`: the equivalence with
  `TauCeti.BoundedSSYT (a + c) (YoungDiagram.rect a b)`.

## Main results

* `TauCeti.BoxPlanePartition.sum_add_sum_compl`: the sizes of a plane partition in the `a × b × c`
  box and of its complement add up to `a * b * c`.
* `TauCeti.BoundedSSYT.boxPlanePartitionEquiv_apply_entry` and
  `TauCeti.BoundedSSYT.val_boxPlanePartitionEquiv_symm_apply`: the entries of the tableau of a plane
  partition, and the values of the plane partition of a tableau.
* `TauCeti.BoundedSSYT.sum_boxPlanePartitionEquiv_entry`: the entries of the tableau of `π` add up
  to `|π| + ∑_((i, j) ∈ rect a b) i`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Examples.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Sections 7.20 and 7.21.
-/

public section

open Finset

namespace TauCeti

/-- A **plane partition in the `a × b × c` box**: a function `Fin a × Fin b → Fin (c + 1)` that is
weakly decreasing in each argument, that is, antitone for the componentwise order on
`Fin a × Fin b`. Its size is the sum `∑ p, (π.val p : ℕ)` of its values. -/
abbrev BoxPlanePartition (a b c : ℕ) : Type :=
  {π : Fin a × Fin b → Fin (c + 1) // Antitone π}

variable {a b c : ℕ}

namespace BoxPlanePartition

/-- The tableau of a plane partition: the entry at `(i, j)` is `π (a - 1 - i, b - 1 - j) + i`. -/
private def toSSYT (π : BoxPlanePartition a b c) :
    SemistandardYoungTableau (YoungDiagram.rect a b) where
  entry i j := if h : i < a ∧ j < b then (π.val (Fin.rev ⟨i, h.1⟩, Fin.rev ⟨j, h.2⟩) : ℕ) + i else 0
  row_weak' {i j₁ j₂} hj hcell := by
    obtain ⟨hi, hj₂⟩ := YoungDiagram.mem_rect.1 hcell
    simp only [hi, hj₂, hj.trans hj₂, and_self, dite_true, add_le_add_iff_right, Fin.val_fin_le]
    exact π.property ⟨le_rfl, Fin.rev_le_rev.2 (Fin.le_def.2 hj.le)⟩
  col_strict' {i₁ i₂ j} hi hcell := by
    obtain ⟨hi₂, hj⟩ := YoungDiagram.mem_rect.1 hcell
    simp only [hi₂, hj, hi.trans hi₂, and_self, dite_true]
    have : π.val (Fin.rev ⟨i₁, hi.trans hi₂⟩, Fin.rev ⟨j, hj⟩) ≤
        π.val (Fin.rev ⟨i₂, hi₂⟩, Fin.rev ⟨j, hj⟩) :=
      π.property ⟨Fin.rev_le_rev.2 (Fin.le_def.2 hi.le), le_rfl⟩
    rw [Fin.le_def] at this
    omega
  zeros' {i j} hnot := dite_eq_right (YoungDiagram.mem_rect.not.1 hnot)

private theorem toSSYT_apply (π : BoxPlanePartition a b c) (i j : ℕ) :
    toSSYT π i j =
      if h : i < a ∧ j < b then (π.val (Fin.rev ⟨i, h.1⟩, Fin.rev ⟨j, h.2⟩) : ℕ) + i else 0 :=
  (rfl)

/-- The tableau of a plane partition, written in the alphabet `{0, …, a + c - 1}`. -/
private def toBoundedSSYT (π : BoxPlanePartition a b c) :
    BoundedSSYT (a + c) (YoungDiagram.rect a b) :=
  ⟨toSSYT π, fun i j hcell => by
    obtain ⟨hi, hj⟩ := YoungDiagram.mem_rect.1 hcell
    rw [toSSYT_apply, dite_eq_left ⟨hi, hj⟩]
    have := (π.val (Fin.rev ⟨i, hi⟩, Fin.rev ⟨j, hj⟩)).isLt
    omega⟩

private theorem toBoundedSSYT_entry (π : BoxPlanePartition a b c) (i j : ℕ) :
    (toBoundedSSYT π).val i j =
      if h : i < a ∧ j < b then (π.val (Fin.rev ⟨i, h.1⟩, Fin.rev ⟨j, h.2⟩) : ℕ) + i else 0 :=
  (rfl)

/-- The value at `(i, j)` of the plane partition of a tableau `T`: the entry of `T` at
`(a - 1 - i, b - 1 - j)` minus its row index `a - 1 - i`. -/
private def ofBoundedSSYT (T : BoundedSSYT (a + c) (YoungDiagram.rect a b)) :
    BoxPlanePartition a b c :=
  ⟨fun p => ⟨T.val p.1.rev p.2.rev - p.1.rev, by
    -- the entry `T r j` is at least `a - 1 - r` below the entry `T (a - 1) j < a + c`
    have hcell : (a - 1, (p.2.rev : ℕ)) ∈ YoungDiagram.rect a b :=
      YoungDiagram.mem_rect.2 ⟨Nat.sub_one_lt_of_lt p.1.isLt, p.2.rev.isLt⟩
    have := T.entry_lt hcell
    have := T.val.entry_add_sub_le_entry (Nat.le_sub_one_of_lt p.1.rev.isLt) hcell
    omega⟩,
  fun p₁ p₂ hp => by
    -- with `r₂ ≤ r₁` and `j₂ ≤ j₁` the reversed indices: `T r₂ j₂ + (r₁ - r₂) ≤ T r₁ j₁`
    have h₁ := T.val.entry_add_sub_le_entry (Fin.le_def.1 (Fin.rev_le_rev.2 hp.1))
      (YoungDiagram.mk_val_mem_rect p₁.1.rev p₂.2.rev)
    have h₂ := T.val.row_weak_of_le (Fin.le_def.1 (Fin.rev_le_rev.2 hp.2))
      (YoungDiagram.mk_val_mem_rect p₁.1.rev p₁.2.rev)
    have h₃ := T.val.le_entry (YoungDiagram.mk_val_mem_rect p₂.1.rev p₂.2.rev)
    rw [Fin.le_def]
    dsimp only
    omega⟩

private theorem val_ofBoundedSSYT_apply (T : BoundedSSYT (a + c) (YoungDiagram.rect a b))
    (p : Fin a × Fin b) :
    ((ofBoundedSSYT T).val p : ℕ) = T.val p.1.rev p.2.rev - p.1.rev :=
  (rfl)

/-- The **box complement** of a plane partition `π` in the `a × b × c` box: the cubes of the box
that are not in the stack of `π`, seen after a half turn of the box. Its value at `(i, j)` is
`c - π (a - 1 - i, b - 1 - j)`. -/
def compl (π : BoxPlanePartition a b c) : BoxPlanePartition a b c :=
  ⟨fun p => (π.val (p.1.rev, p.2.rev)).rev, fun _ _ h =>
    Fin.rev_le_rev.2 (π.property ⟨Fin.rev_le_rev.2 h.1, Fin.rev_le_rev.2 h.2⟩)⟩

@[simp]
theorem val_compl_apply (π : BoxPlanePartition a b c) (p : Fin a × Fin b) :
    π.compl.val p = (π.val (p.1.rev, p.2.rev)).rev := (rfl)

@[simp]
theorem compl_compl (π : BoxPlanePartition a b c) : π.compl.compl = π :=
  Subtype.ext <| funext fun p => by simp

/-- The sizes of a plane partition in the `a × b × c` box and of its complement add up to the
number `a * b * c` of cubes in the box. -/
theorem sum_add_sum_compl (π : BoxPlanePartition a b c) :
    ∑ p, (π.val p : ℕ) + ∑ p, (π.compl.val p : ℕ) = a * b * c := by
  have h : ∑ p, (π.compl.val p : ℕ) = ∑ p, (c - (π.val p : ℕ)) := by
    rw [← Equiv.sum_comp (Fin.revPerm.prodCongr Fin.revPerm)]
    simp [Fin.val_rev]
  rw [h, ← sum_add_distrib, sum_congr rfl fun p _ => Nat.add_sub_of_le (Fin.is_le (π.val p))]
  simp

end BoxPlanePartition

namespace BoundedSSYT

open BoxPlanePartition in
/-- **Plane partitions in a box are rectangular semistandard tableaux.** The plane partitions in
the `a × b × c` box correspond to the semistandard tableaux of shape `YoungDiagram.rect a b` in the
alphabet `{0, …, a + c - 1}`: the tableau of `π` has entry `π (a - 1 - i, b - 1 - j) + i` at the
cell `(i, j)`. -/
def boxPlanePartitionEquiv (a b c : ℕ) :
    BoxPlanePartition a b c ≃ BoundedSSYT (a + c) (YoungDiagram.rect a b) where
  toFun := toBoundedSSYT
  invFun := ofBoundedSSYT
  left_inv π := by
    refine Subtype.ext (funext fun p => Fin.ext ?_)
    rw [val_ofBoundedSSYT_apply, toBoundedSSYT_entry, dite_eq_left ⟨p.1.rev.isLt, p.2.rev.isLt⟩]
    simp only [Fin.eta, Fin.rev_rev, add_tsub_cancel_right]
  right_inv T := by
    refine Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_)
    rw [toBoundedSSYT_entry]
    by_cases h : i < a ∧ j < b
    · rw [dite_eq_left h, val_ofBoundedSSYT_apply]
      have := T.val.le_entry (YoungDiagram.mem_rect.2 h)
      simp only [Fin.rev_rev]
      omega
    · exact (dite_eq_right h).trans (T.val.zeros (YoungDiagram.mem_rect.not.2 h)).symm

/-- The entry of the tableau of a plane partition `π` at a cell `(i, j)` of the rectangle is
`π (a - 1 - i, b - 1 - j) + i`. -/
@[simp]
theorem boxPlanePartitionEquiv_apply_entry (π : BoxPlanePartition a b c) (i : Fin a) (j : Fin b) :
    (boxPlanePartitionEquiv a b c π).val i j = (π.val (i.rev, j.rev) : ℕ) + i :=
  (BoxPlanePartition.toBoundedSSYT_entry π i j).trans (dite_eq_left ⟨i.isLt, j.isLt⟩)

/-- The value at `(i, j)` of the plane partition of a rectangular tableau `T` is the entry of `T`
at `(a - 1 - i, b - 1 - j)` minus `a - 1 - i`. -/
@[simp]
theorem val_boxPlanePartitionEquiv_symm_apply (T : BoundedSSYT (a + c) (YoungDiagram.rect a b))
    (p : Fin a × Fin b) :
    (((boxPlanePartitionEquiv a b c).symm T).val p : ℕ) = T.val p.1.rev p.2.rev - p.1.rev :=
  (rfl)

/-- **The entries of the tableau of a plane partition** `π` in the `a × b × c` box add up to
`|π| + ∑_((i, j) ∈ rect a b) i`: the cell `(i, j)` carries `π (a - 1 - i, b - 1 - j) + i`, and the
half turn permutes the cells. -/
theorem sum_boxPlanePartitionEquiv_entry (π : BoxPlanePartition a b c) :
    ∑ x ∈ (YoungDiagram.rect a b).cells, (boxPlanePartitionEquiv a b c π).val x.1 x.2 =
      ∑ p, (π.val p : ℕ) + ∑ x ∈ (YoungDiagram.rect a b).cells, x.1 := by
  rw [YoungDiagram.sum_cells_rect, YoungDiagram.sum_cells_rect]
  simp only [boxPlanePartitionEquiv_apply_entry, sum_add_distrib]
  congr 1
  exact Equiv.sum_comp (Fin.revPerm.prodCongr Fin.revPerm) fun p => (π.val p : ℕ)

end BoundedSSYT

end TauCeti
