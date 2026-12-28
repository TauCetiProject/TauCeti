/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Circular.ZMod
import TauCeti.Data.Fin.SuccAbove

/-!
# Complementary cyclic intervals in finite grids

This file records finite-set bookkeeping for the clockwise cyclic intervals used by toroidal
grid rectangles. For distinct endpoints `a` and `b`, the two open arcs `cIoo a b` and `cIoo b a`
are disjoint and together contain exactly the points other than `a` and `b`. The half-open arc
`cIco a b` restores the initial endpoint, except in the degenerate case, and indexes the columns
or rows of squares covered by a rectangle.

These lemmas are deliberately stated at the one-dimensional `Fin n` level. Rectangle-pair
arguments for the grid differential can then apply them independently in the column and row
directions before taking products. Subdivision and nesting lemmas live in
`TauCeti.KnotTheory.Grid.CyclicInterval.Subdivision`, reversal and cyclic-rotation lemmas in
`TauCeti.KnotTheory.Grid.CyclicInterval.Rotate`, and the non-interleaving relation on endpoint
pairs in `TauCeti.KnotTheory.Grid.CyclicInterval.Noninterleaving`.

## Main definitions

* `TauCeti.Grid.cIoo`: the clockwise open cyclic interval in `Fin n`.
* `TauCeti.Grid.cIco`: the clockwise half-open arc, the one-dimensional shape of the squares a
  toroidal rectangle covers.

## Main results

* `TauCeti.Grid.mem_cIoo`, `TauCeti.Grid.mem_cIco`: membership in the clockwise open and half-open
  arcs, unfolded as inequalities between standard representatives.
* `TauCeti.Grid.card_cIco`: the length of a half-open arc in standard representatives.
* `TauCeti.Grid.card_cIco_eq_val_sub`: the length of the half-open arc from `a` to `b` is the value
  of `b - a` in the cyclic group `Fin n`; in particular it is less than `n`
  (`TauCeti.Grid.card_cIco_lt`).
* `TauCeti.Grid.natCast_add_card_cIco`: modulo `n`, the number of squares of the half-open arc from
  `a` to `b` is the difference `b - a`.
* `TauCeti.Grid.disjoint_cIco_swap`, `TauCeti.Grid.cIco_union_swap`: opposite nondegenerate
  half-open arcs partition the grid.
* `TauCeti.Grid.disjoint_cIoo_swap`: opposite open arcs are disjoint.
* `TauCeti.Grid.mem_cIoo_or_mem_cIoo_swap_iff`: a point lies in one opposite arc exactly when
  it is not an endpoint.
* `TauCeti.Grid.cIoo_union_swap`: the two opposite arcs cover the endpoint complement.
* `TauCeti.Grid.mem_cIoo_cyclic_left`, `TauCeti.Grid.mem_cIoo_cyclic_right`: the two rotations
  of a cyclic order of three points.
* `TauCeti.Grid.notMem_cIoo_of_mem_cIoo`: if `a` lies on the arc from `d` to `b`, then `d` is not
  on the arc from `a` to `b`.
* `TauCeti.Grid.mem_cIoo_swap_of_notMem`: a point off both endpoints that misses one arc lies on
  the opposite arc.
* `TauCeti.Grid.mem_cIoo_of_mem_cIoo_of_mem_cIoo_swap`: if `a` and `b` lie on opposite arcs from
  `c` to `d`, then `d` lies on the clockwise arc from `a` to `b`.
* `TauCeti.Grid.mem_cIoo_and_mem_cIoo_swap_of_notMem`: cyclic separation is symmetric, so `c` and
  `d` then lie on the two opposite arcs between `a` and `b`.
* `TauCeti.Grid.card_cIoo_add_card_cIoo_swap`: the two arc lengths add to `n - 2`.
* `TauCeti.Grid.mem_cIoo_succAbove_succAbove`,
  `TauCeti.Grid.mem_cIco_succAbove_succAbove`: inserting a point into the cycle with
  `Fin.succAbove` preserves the arcs between old points, and
  `TauCeti.Grid.mem_cIoo_succ_succAbove_succ_succAbove_iff` locates the inserted point.
* `TauCeti.Grid.mem_cIco_succ_succAbove_succ_succAbove_iff`: after inserting a point immediately
  after `i`, a half-open arc between old points is the preimage of the old arc under the collapse
  `Fin.predAbove i`.

## References

The annular cases in the juxtaposition proof of `∂² = 0` for grid complexes use the fact that the
two complementary cyclic intervals partition the non-endpoint columns or rows. The terminology
follows Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and Links*, Chapter 3.
-/

public section

namespace TauCeti

namespace Grid

variable {n : ℕ}

/-- The clockwise open cyclic interval from `a` to `b` in `Fin n`.

If `a < b` in the standard representatives, this is the ordinary open interval
`a < x < b`. If `b ≤ a` and `a ≠ b`, it wraps around `0`, so it is the union of
`a < x` and `x < b`. The interval from a point to itself is empty. -/
noncomputable def cIoo (a b : Fin n) : Finset (Fin n) :=
  ((Set.finite_univ : (Set.univ : Set (Fin n)).Finite).subset
    (Set.subset_univ (Set.cIoo a b : Set (Fin n)))).toFinset

/-- Membership in a clockwise open cyclic interval, unfolded as inequalities between the
standard representatives. -/
@[simp]
theorem mem_cIoo (a b x : Fin n) :
    x ∈ cIoo a b ↔
      a ≠ b ∧
        if a.val < b.val then
          a.val < x.val ∧ x.val < b.val
        else
          a.val < x.val ∨ x.val < b.val := by
  rw [cIoo]
  simp only [Set.Finite.mem_toFinset, Set.mem_cIoo, Fin.sbtw_iff, Fin.lt_def]
  constructor
  · rintro (⟨hax, hxb⟩ | ⟨hxb, hba⟩ | ⟨hba, hax⟩)
    · exact ⟨fun hab => by omega, by simp [hax, hxb]⟩
    · exact ⟨fun hab => by omega, by simp [Nat.not_lt_of_gt hba, hxb]⟩
    · exact ⟨fun hab => by omega, by simp [Nat.not_lt_of_gt hba, hax]⟩
  · intro h
    by_cases hab : a.val < b.val
    · exact Or.inl (by simpa [hab] using h.2)
    · have hba : b.val < a.val := by
        exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt hab) (by omega)
      rcases (by simpa [hab] using h.2) with hax | hxb
      · exact Or.inr (Or.inr ⟨hba, hax⟩)
      · exact Or.inr (Or.inl ⟨hxb, hba⟩)

/-- The open cyclic interval from a point to itself is empty. -/
@[simp]
theorem cIoo_self (a : Fin n) : cIoo a a = ∅ := by
  ext x
  simp

/-- The initial endpoint is not in its open cyclic interval. -/
theorem left_notMem_cIoo (a b : Fin n) : a ∉ cIoo a b := by
  intro ha
  rw [mem_cIoo] at ha
  by_cases hab : a.val < b.val
  · have hinside : a.val < a.val ∧ a.val < b.val := by
      simpa only [hab, ite_true] using ha.2
    exact Nat.lt_irrefl a.val hinside.1
  · have hinside : a.val < a.val ∨ a.val < b.val := by
      simpa only [hab, ite_false] using ha.2
    cases hinside with
    | inl hlt => exact Nat.lt_irrefl a.val hlt
    | inr hlt => exact hab hlt

/-- The terminal endpoint is not in its open cyclic interval. -/
theorem right_notMem_cIoo (a b : Fin n) : b ∉ cIoo a b := by
  intro hb
  rw [mem_cIoo] at hb
  by_cases hab : a.val < b.val
  · have hinside : a.val < b.val ∧ b.val < b.val := by
      simpa only [hab, ite_true] using hb.2
    exact Nat.lt_irrefl b.val hinside.2
  · have hinside : a.val < b.val ∨ b.val < b.val := by
      simpa only [hab, ite_false] using hb.2
    cases hinside with
    | inl hlt => exact hab hlt
    | inr hlt => exact Nat.lt_irrefl b.val hlt

/-- A point in an open cyclic interval differs from its initial endpoint. -/
theorem ne_left_of_mem_cIoo {a b x : Fin n} (h : x ∈ cIoo a b) : x ≠ a := by
  rintro rfl
  exact left_notMem_cIoo _ _ h

/-- A point in an open cyclic interval differs from its terminal endpoint. -/
theorem ne_right_of_mem_cIoo {a b x : Fin n} (h : x ∈ cIoo a b) : x ≠ b := by
  rintro rfl
  exact right_notMem_cIoo _ _ h

/-- The clockwise half-open cyclic interval from `a` to `b` in `Fin n`.

This is the arc that starts at `a` and stops just before `b`, so it is the open arc `cIoo a b`
with its initial endpoint restored, and it is empty when the two endpoints agree. It is the
one-dimensional shape of the set of *squares* a toroidal rectangle covers, whereas `cIoo` is the
shape of the set of grid *points* strictly inside it. Mathlib's circular-order intervals stop at
`Set.cIcc` and `Set.cIoo` precisely because a half-open circular interval cannot be described
without separating the degenerate case, which is why the definition below is by cases. -/
noncomputable def cIco (a b : Fin n) : Finset (Fin n) :=
  if a = b then ∅ else insert a (cIoo a b)

/-- Between distinct endpoints the half-open cyclic interval is the open one with its initial
endpoint restored. -/
theorem cIco_of_ne {a b : Fin n} (h : a ≠ b) : cIco a b = insert a (cIoo a b) := by
  simp only [cIco, h, ite_false]

/-- The half-open cyclic interval from a point to itself is empty. -/
@[simp]
theorem cIco_self (a : Fin n) : cIco a a = ∅ := by
  simp only [cIco, ite_true]

/-- Membership in a clockwise half-open cyclic interval, unfolded as inequalities between the
standard representatives. Only the comparison against the initial endpoint is weakened relative
to `Grid.mem_cIoo`. -/
@[simp]
theorem mem_cIco (a b x : Fin n) :
    x ∈ cIco a b ↔
      a ≠ b ∧
        if a.val < b.val then
          a.val ≤ x.val ∧ x.val < b.val
        else
          a.val ≤ x.val ∨ x.val < b.val := by
  by_cases hab : a = b
  · simp [hab]
  · simp only [cIco_of_ne hab, Finset.mem_insert, mem_cIoo, hab, ne_eq, not_false_eq_true,
      true_and, ← Fin.val_inj]
    split_ifs with h <;> omega

/-- The non-wrapping description of a half-open cyclic interval: when the initial endpoint
precedes the terminal one, the arc is the ordinary half-open interval between them. -/
theorem mem_cIco_iff_of_left_lt_right {a b : Fin n} (h : a.val < b.val) (x : Fin n) :
    x ∈ cIco a b ↔ a.val ≤ x.val ∧ x.val < b.val := by
  rw [mem_cIco]
  have hab : a ≠ b := fun e => by simp [e] at h
  simp [hab, h]

/-- The wrapping description of a half-open cyclic interval: when the terminal endpoint precedes
the initial one, the arc runs off the top and reappears at the bottom. -/
theorem mem_cIco_iff_of_right_lt_left {a b : Fin n} (h : b.val < a.val) (x : Fin n) :
    x ∈ cIco a b ↔ a.val ≤ x.val ∨ x.val < b.val := by
  rw [mem_cIco]
  have hab : a ≠ b := fun e => by simp [e] at h
  simp [hab, Nat.not_lt_of_gt h]

/-- The initial endpoint of a nondegenerate half-open cyclic interval belongs to it. -/
theorem left_mem_cIco {a b : Fin n} (h : a ≠ b) : a ∈ cIco a b := by
  rw [cIco_of_ne h]
  exact Finset.mem_insert_self _ _

/-- A half-open cyclic interval is empty exactly when its endpoints coincide. -/
@[simp]
theorem cIco_eq_empty_iff {a b : Fin n} : cIco a b = ∅ ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ cIco_self a⟩
  by_contra hab
  exact Finset.ne_empty_of_mem (left_mem_cIco hab) h

/-- The terminal endpoint is not in its half-open cyclic interval. -/
theorem right_notMem_cIco (a b : Fin n) : b ∉ cIco a b := by
  by_cases hab : a = b
  · simp [hab]
  · rw [cIco_of_ne hab, Finset.mem_insert]
    exact fun h => h.elim (fun hba => hab hba.symm) (right_notMem_cIoo a b)

/-- The endpoints of a nonempty half-open cyclic interval are distinct. -/
theorem ne_of_mem_cIco {a b x : Fin n} (h : x ∈ cIco a b) : a ≠ b := fun hab => by
  rw [hab, cIco_self] at h
  exact absurd h (Finset.notMem_empty x)

/-- A point of a half-open cyclic interval other than its initial endpoint lies in the open
interval with the same endpoints. -/
theorem mem_cIoo_of_mem_cIco {a b x : Fin n} (h : x ∈ cIco a b) (hx : x ≠ a) : x ∈ cIoo a b := by
  rw [cIco_of_ne (ne_of_mem_cIco h), Finset.mem_insert] at h
  exact h.resolve_left hx

/-- The open cyclic interval is contained in the half-open one with the same endpoints. -/
theorem cIoo_subset_cIco (a b : Fin n) : cIoo a b ⊆ cIco a b := by
  by_cases hab : a = b
  · simp [hab]
  · rw [cIco_of_ne hab]
    exact Finset.subset_insert _ _

/-- A nondegenerate half-open cyclic interval has one more point than the corresponding open
interval. -/
theorem card_cIco_of_ne {a b : Fin n} (h : a ≠ b) :
    (cIco a b).card = (cIoo a b).card + 1 := by
  rw [cIco_of_ne h, Finset.card_insert_of_notMem (left_notMem_cIoo a b)]

/-- A non-wrapping half-open cyclic interval is the ordinary half-open interval in `Fin n`. -/
theorem cIco_eq_Ico_of_lt {a b : Fin n} (h : a.val < b.val) :
    cIco a b = Finset.Ico a b := by
  ext x
  rw [mem_cIco_iff_of_left_lt_right h]
  simp only [Finset.mem_Ico, Fin.le_def, Fin.lt_def]

/-- A wrapping half-open cyclic interval is the union of the final segment starting at its
initial endpoint and the initial segment ending before its terminal endpoint. -/
theorem cIco_eq_Ici_union_Iio_of_lt {a b : Fin n} (h : b.val < a.val) :
    cIco a b = Finset.Ici a ∪ Finset.Iio b := by
  ext x
  rw [mem_cIco_iff_of_right_lt_left h]
  simp only [Finset.mem_union, Finset.mem_Ici, Finset.mem_Iio, Fin.le_def, Fin.lt_def]

/-- The cardinality of a clockwise half-open cyclic interval, including the degenerate case. -/
@[simp]
theorem card_cIco (a b : Fin n) :
    (cIco a b).card =
      if a = b then 0
      else if a.val < b.val then b.val - a.val else n - a.val + b.val := by
  by_cases hab : a = b
  · simp [hab]
  by_cases hlt : a.val < b.val
  · rw [cIco_eq_Ico_of_lt hlt]
    simp [hab, hlt, Fin.card_Ico]
  · have hgt : b.val < a.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (fun h => hab (Fin.val_inj.mp h.symm))
    rw [cIco_eq_Ici_union_Iio_of_lt hgt,
      Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]
        intro x hx hxb
        simp only [Finset.mem_Ici, Finset.mem_Iio, Fin.le_def, Fin.lt_def] at hx hxb
        omega)]
    simp [hab, hlt, Fin.card_Ici, Fin.card_Iio]

/-- The number of points of the half-open arc from `a` to `b` is the value of the difference `b - a`
in the cyclic group `Fin n`. -/
theorem card_cIco_eq_val_sub (a b : Fin n) : (cIco a b).card = (b - a).val := by
  have := a.isLt
  have := b.isLt
  rw [card_cIco, Fin.val_sub]
  split_ifs with h1 h2
  · rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
  · rw [show n - a.val + b.val = b.val - a.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · have : a.val ≠ b.val := fun h ↦ h1 (Fin.ext h)
    rw [Nat.mod_eq_of_lt (by omega)]

/-- A clockwise half-open cyclic interval is never the whole cycle. -/
theorem card_cIco_lt (a b : Fin n) : (cIco a b).card < n :=
  (card_cIco_eq_val_sub a b).trans_lt (b - a).isLt

/-- The number of points of the half-open arc from `a` to `b` is the difference `b - a`
modulo `n`. -/
theorem natCast_add_card_cIco (a b : Fin n) :
    ((a : ℕ) : ZMod n) + ((cIco a b).card : ℕ) = ((b : ℕ) : ZMod n) := by
  rw [card_cIco]
  split_ifs with h1 h2
  · simp [h1]
  · rw [Nat.cast_sub h2.le, add_sub_cancel]
  · rw [Nat.cast_add, Nat.cast_sub a.isLt.le, ZMod.natCast_self, zero_sub,
      add_neg_cancel_left]

/-- Opposite half-open cyclic intervals are disjoint. -/
theorem disjoint_cIco_swap (a b : Fin n) : Disjoint (cIco a b) (cIco b a) := by
  rw [Finset.disjoint_left]
  intro x hxab hxba
  rw [mem_cIco] at hxab hxba
  by_cases hab : a.val < b.val
  · have hba : ¬b.val < a.val := Nat.not_lt.mpr (Nat.le_of_lt hab)
    simp only [hab, hba, ite_true, ite_false] at hxab hxba
    omega
  · have hba : b.val < a.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_gt hab) (fun e => hxab.1 (Fin.val_inj.mp e.symm))
    simp only [hab, hba, ite_true, ite_false] at hxab hxba
    omega

/-- Opposite nondegenerate half-open cyclic intervals partition the grid. -/
@[simp]
theorem cIco_union_swap {a b : Fin n} (h : a ≠ b) :
    cIco a b ∪ cIco b a = Finset.univ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  rw [mem_cIco, mem_cIco]
  by_cases hab : a.val < b.val
  · have hba : ¬b.val < a.val := Nat.not_lt.mpr (Nat.le_of_lt hab)
    simp only [h, h.symm, ne_eq, not_false_eq_true, true_and, hab, hba, ite_true, ite_false]
    omega
  · have hba : b.val < a.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_gt hab) (fun e => h (Fin.val_inj.mp e.symm))
    simp only [h, h.symm, ne_eq, not_false_eq_true, true_and, hab, hba, ite_true, ite_false]
    omega

/-- The cardinalities of opposite nondegenerate half-open cyclic intervals add to the grid
size. -/
theorem card_cIco_add_card_cIco_swap {a b : Fin n} (h : a ≠ b) :
    (cIco a b).card + (cIco b a).card = n := by
  have hcard := congrArg Finset.card (cIco_union_swap h)
  rw [Finset.card_union_of_disjoint (disjoint_cIco_swap a b), Finset.card_univ,
    Fintype.card_fin] at hcard
  exact hcard

/-- A point lies outside a nondegenerate half-open cyclic interval exactly when it lies in the
opposite one. -/
theorem notMem_cIco_iff_mem_cIco_swap {a b x : Fin n} (h : a ≠ b) :
    x ∉ cIco a b ↔ x ∈ cIco b a := by
  have hx : x ∈ cIco a b ∪ cIco b a := (cIco_union_swap h).symm ▸ Finset.mem_univ x
  exact ⟨fun hab => (Finset.mem_union.1 hx).resolve_left hab,
    fun hba hab => Finset.disjoint_left.1 (disjoint_cIco_swap a b) hab hba⟩

/-- A point cannot lie in both open cyclic intervals with the same endpoints but opposite
orientations. -/
private theorem not_mem_cIoo_and_cIoo_swap (a b x : Fin n) :
    ¬(x ∈ cIoo a b ∧ x ∈ cIoo b a) := by
  rw [mem_cIoo, mem_cIoo]
  rintro ⟨hxab, hxba⟩
  by_cases hab : a.val < b.val
  · have hxab' : a.val < x.val ∧ x.val < b.val := by
      simpa [hab] using hxab.2
    have hbxa : ¬ b.val < a.val := Nat.not_lt.mpr (Nat.le_of_lt hab)
    have hxba' : b.val < x.val ∨ x.val < a.val := by
      simpa [hbxa] using hxba.2
    omega
  · have hxab' : a.val < x.val ∨ x.val < b.val := by
      simpa [hab] using hxab.2
    have hba : b.val < a.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hab) (by omega)
    have hxba' : b.val < x.val ∧ x.val < a.val := by
      simpa [hba] using hxba.2
    omega

/-- Opposite open cyclic intervals with the same endpoints are disjoint. -/
theorem disjoint_cIoo_swap (a b : Fin n) : Disjoint (cIoo a b) (cIoo b a) := by
  rw [Finset.disjoint_iff_ne]
  intro x hx y hy hxy
  subst hxy
  exact not_mem_cIoo_and_cIoo_swap a b x ⟨hx, hy⟩

/-- Membership in one of the two opposite cyclic intervals is the same as being neither
endpoint. -/
theorem mem_cIoo_or_mem_cIoo_swap_iff {a b x : Fin n} (h : a ≠ b) :
    x ∈ cIoo a b ∨ x ∈ cIoo b a ↔ x ≠ a ∧ x ≠ b := by
  constructor
  · rintro (hx | hx)
    · exact ⟨fun hxa => left_notMem_cIoo a b (hxa ▸ hx),
        fun hxb => right_notMem_cIoo a b (hxb ▸ hx)⟩
    · exact ⟨fun hxa => right_notMem_cIoo b a (hxa ▸ hx),
        fun hxb => left_notMem_cIoo b a (hxb ▸ hx)⟩
  · intro hx
    by_cases hab : a.val < b.val
    · by_cases hax : a.val < x.val
      · by_cases hxb : x.val < b.val
        · exact Or.inl ((mem_cIoo a b x).mpr ⟨h, by simp [hab, hax, hxb]⟩)
        · exact Or.inr ((mem_cIoo b a x).mpr ⟨h.symm, by
            have hbxa : ¬ b.val < a.val := Nat.not_lt.mpr (Nat.le_of_lt hab)
            have hbx : b.val < x.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hxb) (by omega)
            simp [hbxa, hbx]⟩)
      · exact Or.inr ((mem_cIoo b a x).mpr ⟨h.symm, by
          have hbxa : ¬ b.val < a.val := Nat.not_lt.mpr (Nat.le_of_lt hab)
          have hxa : x.val < a.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hax) (by omega)
          simp [hbxa, hxa]⟩)
    · have hba : b.val < a.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hab) (by omega)
      by_cases hbx : b.val < x.val
      · by_cases hxa : x.val < a.val
        · exact Or.inr ((mem_cIoo b a x).mpr ⟨h.symm, by simp [hba, hbx, hxa]⟩)
        · exact Or.inl ((mem_cIoo a b x).mpr ⟨h, by
            have hax : a.val < x.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hxa) (by omega)
            simp [hab, hax]⟩)
      · exact Or.inl ((mem_cIoo a b x).mpr ⟨h, by
          have hxb : x.val < b.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hbx) (by omega)
          simp [hab, hxb]⟩)

/-- A point outside the clockwise interval from `a` to `b` is either an endpoint or lies in
the opposite clockwise interval. -/
theorem not_mem_cIoo_iff {a b x : Fin n} (h : a ≠ b) :
    x ∉ cIoo a b ↔ x = a ∨ x = b ∨ x ∈ cIoo b a := by
  constructor
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    by_cases hxb : x = b
    · exact Or.inr (Or.inl hxb)
    · exact Or.inr (Or.inr ((mem_cIoo_or_mem_cIoo_swap_iff h).mpr ⟨hxa, hxb⟩ |>.resolve_left hx))
  · intro hx
    rcases hx with hxa | hxb | hx
    · rw [hxa]
      exact left_notMem_cIoo a b
    · rw [hxb]
      exact right_notMem_cIoo a b
    · intro hxab
      exact not_mem_cIoo_and_cIoo_swap a b x ⟨hxab, hx⟩

/-- For distinct endpoints, the closed cyclic interval from `a` to `b` is the complement of the
open cyclic interval from `b` to `a`. -/
theorem mem_insert_cIco_iff_notMem_cIoo {a b x : Fin n} (h : a ≠ b) :
    x ∈ insert b (cIco a b) ↔ x ∉ cIoo b a := by
  rw [not_mem_cIoo_iff h.symm, cIco_of_ne h, Finset.mem_insert, Finset.mem_insert]

/-- Rotating a cyclic order: if `b` lies on the clockwise arc from `a` to `c`, then `c` lies on
the clockwise arc from `b` to `a`. -/
theorem mem_cIoo_cyclic_left {a b c : Fin n} (h : b ∈ cIoo a c) : c ∈ cIoo b a := by
  simp only [cIoo, Set.Finite.mem_toFinset, Set.mem_cIoo] at h ⊢
  exact sbtw_cyclic_left h

/-- Rotating a cyclic order the other way: if `b` lies on the clockwise arc from `a` to `c`, then
`a` lies on the clockwise arc from `c` to `b`. -/
theorem mem_cIoo_cyclic_right {a b c : Fin n} (h : b ∈ cIoo a c) : a ∈ cIoo c b := by
  simp only [cIoo, Set.Finite.mem_toFinset, Set.mem_cIoo] at h ⊢
  exact sbtw_cyclic_right h

/-- If `a` lies on the clockwise arc from `d` to `b`, then `d` does not lie on the clockwise arc
from `a` to `b`. -/
theorem notMem_cIoo_of_mem_cIoo {a b d : Fin n} (h : a ∈ cIoo d b) : d ∉ cIoo a b := fun h' =>
  (Finset.disjoint_left.mp (disjoint_cIoo_swap a b)) h' (mem_cIoo_cyclic_right h)

/-- A point off both endpoints and outside one cyclic arc lies on the opposite arc. -/
theorem mem_cIoo_swap_of_notMem {a b u : Fin n} (hab : a ≠ b)
    (hua : u ≠ a) (hub : u ≠ b) (hout : u ∉ cIoo a b) : u ∈ cIoo b a :=
  ((mem_cIoo_or_mem_cIoo_swap_iff hab).mpr ⟨hua, hub⟩).resolve_left hout

/-- If `a` and `b` lie on opposite arcs from `c` to `d`, then `d` lies on the clockwise arc from
`a` to `b`.

If `a` lies on the clockwise arc from `c` to `d` while `b` lies on the opposite arc, then the four
points occur in the cyclic order `c`, `a`, `d`, `b`, so `d` lies on the clockwise arc from `a` to
`b`. -/
theorem mem_cIoo_of_mem_cIoo_of_mem_cIoo_swap {a b c d : Fin n} (ha : a ∈ cIoo c d)
    (hb : b ∈ cIoo d c) : d ∈ cIoo a b := by
  simp only [cIoo, Set.Finite.mem_toFinset, Set.mem_cIoo] at ha hb ⊢
  exact sbtw_cyclic_left (sbtw_trans_left (sbtw_cyclic_left hb) ha)

/-- Cyclic separation is symmetric: if `a` lies on the clockwise arc from `c` to `d` while `b`,
distinct from both endpoints, lies off it, then `c` and `d` lie on the two opposite arcs between
`a` and `b`. -/
theorem mem_cIoo_and_mem_cIoo_swap_of_notMem {a b c d : Fin n} (hbc : b ≠ c) (hbd : b ≠ d)
    (hbout : b ∉ cIoo c d) (ha : a ∈ cIoo c d) :
    d ∈ cIoo a b ∧ c ∈ cIoo b a :=
  have hb := mem_cIoo_swap_of_notMem ((mem_cIoo c d a).mp ha).1 hbc hbd hbout
  ⟨mem_cIoo_of_mem_cIoo_of_mem_cIoo_swap ha hb, mem_cIoo_of_mem_cIoo_of_mem_cIoo_swap hb ha⟩

/-- The two opposite cyclic intervals cover exactly the complement of their endpoints. -/
@[simp]
theorem cIoo_union_swap {a b : Fin n} (h : a ≠ b) :
    cIoo a b ∪ cIoo b a = (Finset.univ.erase a).erase b := by
  ext x
  rw [Finset.mem_union, mem_cIoo_or_mem_cIoo_swap_iff h]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨hxa, hxb⟩
    exact ⟨hxb, hxa⟩
  · rintro ⟨hxb, hxa⟩
    exact ⟨hxa, hxb⟩

/-- The opposite cyclic interval is the endpoint complement with the first interval removed. -/
theorem cIoo_swap_eq_erase_erase_sdiff {a b : Fin n} (h : a ≠ b) :
    cIoo b a = (Finset.univ.erase a).erase b \ cIoo a b := by
  ext x
  constructor
  · intro hx
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [← cIoo_union_swap h]
      exact Finset.mem_union_right _ hx
    · intro hxab
      exact not_mem_cIoo_and_cIoo_swap a b x ⟨hxab, hx⟩
  · intro hx
    have hxu : x ∈ cIoo a b ∪ cIoo b a := by
      rw [cIoo_union_swap h]
      exact (Finset.mem_sdiff.mp hx).1
    rcases Finset.mem_union.mp hxu with hxab | hxba
    · exact ((Finset.mem_sdiff.mp hx).2 hxab).elim
    · exact hxba

/-- The two complementary cyclic intervals have total cardinality `n - 2`. -/
theorem card_cIoo_add_card_cIoo_swap {a b : Fin n} (h : a ≠ b) :
    (cIoo a b).card + (cIoo b a).card = n - 2 := by
  have hcard := congrArg Finset.card (cIoo_union_swap h)
  rw [Finset.card_union_of_disjoint (disjoint_cIoo_swap a b)] at hcard
  have hbmem : b ∈ (Finset.univ : Finset (Fin n)).erase a := by
    simp [h.symm]
  rw [Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- In a grid of size at most two, every open cyclic interval is empty. There are no grid points
strictly between two endpoints on either of the two complementary arcs. -/
theorem cIoo_eq_empty_of_le_two (hn : n ≤ 2) (a b : Fin n) : cIoo a b = ∅ := by
  by_cases hab : a = b
  · simp [hab]
  · apply Finset.card_eq_zero.mp
    have hsum := card_cIoo_add_card_cIoo_swap hab
    have hcard : (cIoo a b).card = 0 := by omega
    exact hcard

/-! ### Inserting a point into a cycle -/

/-- Inserting a new point into the cycle `Fin n` preserves the clockwise open arcs between old
points. -/
theorem mem_cIoo_succAbove_succAbove (p : Fin (n + 1)) (a b x : Fin n) :
    p.succAbove x ∈ cIoo (p.succAbove a) (p.succAbove b) ↔ x ∈ cIoo a b := by
  simp only [mem_cIoo, ne_eq, Fin.succAbove, Fin.lt_def, ← Fin.val_inj]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- Inserting a new point into the cycle `Fin n` preserves the clockwise half-open arcs between
old points. -/
theorem mem_cIco_succAbove_succAbove (p : Fin (n + 1)) (a b x : Fin n) :
    p.succAbove x ∈ cIco (p.succAbove a) (p.succAbove b) ↔ x ∈ cIco a b := by
  simp only [mem_cIco, ne_eq, Fin.succAbove, Fin.lt_def, ← Fin.val_inj]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- A point inserted immediately after `i` lies strictly inside the arc between two old points
exactly when the arc passes from `i` to its successor, that is, when `i` lies in the half-open
arc. -/
theorem mem_cIoo_succ_succAbove_succ_succAbove_iff (i a b : Fin n) :
    i.succ ∈ cIoo (i.succ.succAbove a) (i.succ.succAbove b) ↔ i ∈ cIco a b := by
  simp only [mem_cIoo, mem_cIco, ne_eq, Fin.succAbove, Fin.lt_def, ← Fin.val_inj]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- Collapsing the point inserted immediately after `i` back onto `i` with `Fin.predAbove`
identifies the half-open arcs between old points before and after the insertion. -/
theorem mem_cIco_succ_succAbove_succ_succAbove_iff (i a b : Fin n) (x : Fin (n + 1)) :
    x ∈ cIco (i.succ.succAbove a) (i.succ.succAbove b) ↔ i.predAbove x ∈ cIco a b := by
  induction x using Fin.succAboveCases i.succ with
  | x =>
    rw [Fin.predAbove_succ_self]
    simp only [mem_cIco, ne_eq, Fin.succAbove, Fin.lt_def, ← Fin.val_inj]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  | p c => rw [Fin.predAbove_succ_succAbove, mem_cIco_succAbove_succAbove]

/-- The cyclic predecessor of the terminal endpoint `i.succ` lies in every nondegenerate
half-open arc ending there. -/
theorem castSucc_mem_cIco_succ {a : Fin (n + 1)} {i : Fin n} (h : a ≠ i.succ) :
    i.castSucc ∈ cIco a i.succ := by
  rw [ne_eq, ← Fin.val_inj, Fin.val_succ] at h
  simp only [mem_cIco, ne_eq, ← Fin.val_inj, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

end Grid

end TauCeti
