/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.OrderIso
public import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The smallest and the largest coordinate

For a nonempty finite type `ι` and a linear order `α`, `TauCeti.minCoord a` and
`TauCeti.maxCoord a` are the smallest and the largest coordinate of `a : ι → α`. Translating every
coordinate by `c` translates both by `c` (`TauCeti.minCoord_add`, `TauCeti.maxCoord_add`), and
subtracting the smallest coordinate lands on a point with nonnegative coordinates, one of which
vanishes (`TauCeti.sub_minCoord_nonneg`, `TauCeti.exists_sub_minCoord_eq_zero`). They are the
depth coordinates of the diagonal collars of the quadrant
(`TauCeti.euclideanQuadrantBoundaryProdHomeomorph`) and of the faces of a corner
(`TauCeti.cornerFacesCollar`). Their continuity is in `TauCeti.Topology.Order.MinCoord`.

Both are monotone in `a` (`TauCeti.minCoord_mono`, `TauCeti.maxCoord_mono`). Replacing one summand
decreases the maximum by at most its decrease at a maximizer of the original sum
(`TauCeti.maxCoord_sum_sub_update_le`).

When addition is monotone on both sides, `TauCeti.le_minCoord_add` gives
superadditivity of the minimum and `TauCeti.maxCoord_add_le` gives subadditivity of the maximum.
In an additive group with monotone right translations, `TauCeti.le_maxCoord_add_sub_of_eq_maxCoord`
bounds the change from below at a maximizing coordinate. In a linearly ordered additive
commutative group, `Finset.sum_maxCoord_sub_maxCoord_sum_erase_le` bounds the sum of the
differences obtained by omitting each summand in turn.
-/

public section

open Finset

namespace TauCeti

variable {ι α : Type*} [Fintype ι] [Nonempty ι]

section LinearOrder

variable [LinearOrder α]

/-- The smallest coordinate of `a : ι → α`. -/
noncomputable def minCoord (a : ι → α) : α :=
  univ.inf' univ_nonempty a

/-- The largest coordinate of `a : ι → α`. -/
noncomputable def maxCoord (a : ι → α) : α :=
  univ.sup' univ_nonempty a

theorem minCoord_def (a : ι → α) : minCoord a = univ.inf' univ_nonempty a :=
  (rfl)

theorem maxCoord_def (a : ι → α) : maxCoord a = univ.sup' univ_nonempty a :=
  (rfl)

theorem minCoord_le (a : ι → α) (i : ι) : minCoord a ≤ a i :=
  inf'_le a (mem_univ i)

theorem le_maxCoord (a : ι → α) (i : ι) : a i ≤ maxCoord a :=
  le_sup' a (mem_univ i)

@[simp]
theorem le_minCoord_iff {a : ι → α} {b : α} : b ≤ minCoord a ↔ ∀ i, b ≤ a i := by
  simp [minCoord]

@[simp]
theorem lt_minCoord_iff {a : ι → α} {b : α} : b < minCoord a ↔ ∀ i, b < a i := by
  simp [minCoord]

@[simp]
theorem maxCoord_le_iff {a : ι → α} {b : α} : maxCoord a ≤ b ↔ ∀ i, a i ≤ b := by
  simp [maxCoord]

@[simp]
theorem maxCoord_lt_iff {a : ι → α} {b : α} : maxCoord a < b ↔ ∀ i, a i < b := by
  simp [maxCoord]

theorem minCoord_mono : Monotone (minCoord : (ι → α) → α) :=
  fun a _ h ↦ le_minCoord_iff.2 fun i ↦ (minCoord_le a i).trans (h i)

theorem maxCoord_mono : Monotone (maxCoord : (ι → α) → α) :=
  fun _ b h ↦ maxCoord_le_iff.2 fun i ↦ (h i).trans (le_maxCoord b i)

theorem exists_eq_minCoord (a : ι → α) : ∃ i, a i = minCoord a :=
  let ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty a
  ⟨i, hi.symm⟩

theorem exists_eq_maxCoord (a : ι → α) : ∃ i, a i = maxCoord a :=
  let ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty a
  ⟨i, hi.symm⟩

/-- A lower bound of the coordinates that is one of them is the smallest coordinate. -/
theorem minCoord_eq_of_forall_ge {a : ι → α} {b : α} (h : ∀ i, b ≤ a i) {i : ι} (hi : a i = b) :
    minCoord a = b :=
  le_antisymm (hi ▸ minCoord_le a i) (le_minCoord_iff.2 h)

/-- An upper bound of the coordinates that is one of them is the largest coordinate. -/
theorem maxCoord_eq_of_forall_le {a : ι → α} {b : α} (h : ∀ i, a i ≤ b) {i : ι} (hi : a i = b) :
    maxCoord a = b :=
  le_antisymm (maxCoord_le_iff.2 h) (hi ▸ le_maxCoord a i)

/-- If addition is monotone on both sides, the smallest coordinate of a sum is at least
the sum of the smallest coordinates. -/
theorem le_minCoord_add [Add α] [AddLeftMono α] [AddRightMono α] (a b : ι → α) :
    minCoord a + minCoord b ≤ minCoord (a + b) := by
  simp only [le_minCoord_iff, Pi.add_apply]
  exact fun i ↦ add_le_add (minCoord_le a i) (minCoord_le b i)

/-- If addition is monotone on both sides, the largest coordinate of a sum is at most
the sum of the largest coordinates. -/
theorem maxCoord_add_le [Add α] [AddLeftMono α] [AddRightMono α] (a b : ι → α) :
    maxCoord (a + b) ≤ maxCoord a + maxCoord b := by
  simp only [maxCoord_le_iff, Pi.add_apply]
  exact fun i ↦ add_le_add (le_maxCoord a i) (le_maxCoord b i)

end LinearOrder

section OrderedGroup

variable [AddGroup α] [LinearOrder α] [AddRightMono α]

@[simp]
theorem minCoord_add (a : ι → α) (c : α) : minCoord (fun i ↦ a i + c) = minCoord a + c :=
  (map_finset_inf' (OrderIso.addRight c) univ_nonempty a).symm

@[simp]
theorem maxCoord_add (a : ι → α) (c : α) : maxCoord (fun i ↦ a i + c) = maxCoord a + c :=
  (map_finset_sup' (OrderIso.addRight c) univ_nonempty a).symm

@[simp]
theorem minCoord_sub (a : ι → α) (c : α) : minCoord (fun i ↦ a i - c) = minCoord a - c := by
  simp [sub_eq_add_neg]

@[simp]
theorem maxCoord_sub (a : ι → α) (c : α) : maxCoord (fun i ↦ a i - c) = maxCoord a - c := by
  simp [sub_eq_add_neg]

/-- Subtracting the smallest coordinate leaves nonnegative coordinates. -/
theorem sub_minCoord_nonneg (a : ι → α) (i : ι) : 0 ≤ a i - minCoord a :=
  sub_nonneg.2 (minCoord_le a i)

omit [AddRightMono α] in
/-- Subtracting the smallest coordinate makes some coordinate vanish. -/
theorem exists_sub_minCoord_eq_zero (a : ι → α) : ∃ i, a i - minCoord a = 0 :=
  let ⟨i, hi⟩ := exists_eq_minCoord a
  ⟨i, sub_eq_zero.2 hi⟩

/-- In an additive group with monotone right translations, adding `b` on the left increases
the largest coordinate by at least `b i` at any maximizing coordinate `i` of `a`. -/
theorem le_maxCoord_add_sub_of_eq_maxCoord {a : ι → α} {i : ι} (hi : a i = maxCoord a)
    (b : ι → α) : b i ≤ maxCoord (b + a) - maxCoord a := by
  rw [le_sub_iff_add_le, ← hi]
  simpa only [Pi.add_apply] using le_maxCoord (b + a) i

end OrderedGroup

/-- Replacing one summand decreases the largest coordinate by at most the decrease
at any maximizing coordinate of the original sum. -/
theorem maxCoord_sum_sub_update_le {κ : Type*} [DecidableEq κ] {u : Finset κ}
    [AddCommGroup α] [LinearOrder α] [AddLeftMono α] {x : κ → ι → α} {s : ι}
    (hs : (∑ j ∈ u, x j) s = maxCoord (∑ j ∈ u, x j)) {i : κ} (hi : i ∈ u) (y : ι → α) :
    maxCoord (∑ j ∈ u, x j) - maxCoord (∑ j ∈ u, Function.update x i y j) ≤ x i s - y s := by
  have he : y - x i + ∑ j ∈ u, x j = ∑ j ∈ u, Function.update x i y j := by
    rw [add_comm]
    simpa only [add_comm (x i), sub_add_cancel] using (sum_update_add_of_mem hi x (y - x i)).symm
  have h := le_maxCoord_add_sub_of_eq_maxCoord hs (y - x i)
  rw [he, Pi.sub_apply] at h
  simpa only [neg_sub] using neg_le_neg_iff.mpr h

/-- In a linearly ordered additive commutative group, the sum of the changes in the largest
coordinate when removing each summand in turn is at most the largest coordinate of the sum. -/
theorem _root_.Finset.sum_maxCoord_sub_maxCoord_sum_erase_le {κ : Type*} [DecidableEq κ]
    [AddCommGroup α] [LinearOrder α] [AddLeftMono α] (u : Finset κ) (x : κ → ι → α) :
    ∑ i ∈ u, (maxCoord (∑ j ∈ u, x j) - maxCoord (∑ j ∈ u.erase i, x j)) ≤
      maxCoord (∑ j ∈ u, x j) := by
  obtain ⟨s, hs⟩ := exists_eq_maxCoord (∑ i ∈ u, x i)
  rw [Finset.sum_apply] at hs
  refine (sum_le_sum (g := fun i ↦ x i s) fun i hi ↦ ?_).trans_eq hs
  rw [sub_le_iff_le_add, ← hs, ← add_sum_erase _ _ hi]
  refine add_le_add le_rfl ?_
  simpa only [Finset.sum_apply] using le_maxCoord (∑ j ∈ u.erase i, x j) s

end TauCeti
