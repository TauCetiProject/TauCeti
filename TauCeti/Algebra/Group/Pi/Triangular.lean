/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Sort
public import Mathlib.Logic.Function.DependsOn

/-!
# Forward substitution for nonlinear triangular coordinate changes

Suppose the correction to each coordinate depends only on inputs of strictly
lower rank. A single pass in nondecreasing order inverts addition of the
correction. Equal ranks are allowed and each coordinate may itself be a block.
-/

public section

noncomputable section

namespace TauCeti

open Function

variable {ι β : Type*} {E : ι → Type*}

/-- A correction in row `i` can only depend on rows strictly earlier in the ranking. -/
@[expose] def DependsOnLowerRanks [LT β] (rank : ι → β) (f : (∀ i, E i) → (∀ i, E i)) : Prop :=
  ∀ i, DependsOn (fun x ↦ f x i) {j | rank j < rank i}

/-- Subtract successive corrections, using the entries already recovered. -/
@[expose] def forwardSubstitute [DecidableEq ι] [∀ i, AddGroup (E i)]
    (f : (∀ i, E i) → (∀ i, E i)) : List ι → (∀ i, E i) → (∀ i, E i)
  | [], y => y
  | i :: l, y => forwardSubstitute f l (update y i (y i - f y i))

namespace DependsOnLowerRanks

section Inversion

variable [DecidableEq ι] [∀ i, AddGroup (E i)] [Preorder β]
  {rank : ι → β} {f : (∀ i, E i) → (∀ i, E i)} (hf : DependsOnLowerRanks rank f)
include hf

/-- Every partial pass is injective, even with repeated or out-of-order rows. -/
theorem injective_forwardSubstitute (l : List ι) : Injective (forwardSubstitute f l) := by
  induction l with
  | nil => exact injective_id
  | cons i l ih =>
    intro x y h
    have he := ih h
    have hne (j : ι) (hj : j ≠ i) : x j = y j := by
      simpa only [update_of_ne hj] using congrFun he j
    have hfi := hf i (x := x) (y := y) fun j hj ↦
      hne j (ne_of_apply_ne rank (show rank j < rank i from hj).ne)
    funext j
    by_cases hj : j = i
    · subst j
      simpa only [update_self, hfi, sub_left_inj] using congrFun he i
    exact hne j hj

private theorem recover (l : List ι) (hl : l.Nodup)
    (hs : l.Pairwise fun i j ↦ rank i ≤ rank j) (x y : ∀ i, E i)
    (hy : ∀ i, y i = if i ∈ l then x i + f x i else x i) :
    forwardSubstitute f l y = x := by
  induction l generalizing y with
  | nil =>
    exact funext fun i ↦ by simpa [forwardSubstitute] using hy i
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hle, hs⟩ := List.pairwise_cons.mp hs
    have hfi := hf i (x := y) (y := x) fun j hj ↦ by
      change rank j < rank i at hj
      have hne := ne_of_apply_ne rank hj.ne
      have hnot : j ∉ l := fun h ↦ hj.not_ge (hle j h)
      simpa [hne, hnot] using hy j
    rw [forwardSubstitute]
    apply ih hl hs
    intro j
    by_cases hj : j = i
    · subst j
      simp [hi, hfi, hy i]
    simpa [hj] using hy j

/-- One substitution per coordinate suffices. No order among tied rows is prescribed. -/
theorem forwardSubstitute_add {l : List ι} (hl : l.Nodup)
    (hs : l.Pairwise fun i j ↦ rank i ≤ rank j) (hall : ∀ i, i ∈ l) (x : ∀ i, E i) :
    forwardSubstitute f l (x + f x) = x :=
  hf.recover l hl hs x _ (fun i ↦ by simp [hall])

/-- A row order for forward substitution gives a two-sided inverse. -/
def equivAddCorrectionOfList {l : List ι} (hl : l.Nodup)
    (hs : l.Pairwise fun i j ↦ rank i ≤ rank j) (hall : ∀ i, i ∈ l) :
    (∀ i, E i) ≃ (∀ i, E i) where
  toFun x := x + f x
  invFun := forwardSubstitute f l
  left_inv := hf.forwardSubstitute_add hl hs hall
  right_inv _ := hf.injective_forwardSubstitute l (hf.forwardSubstitute_add hl hs hall _)

variable {l : List ι} (hl : l.Nodup)
  (hs : l.Pairwise fun i j ↦ rank i ≤ rank j) (hall : ∀ i, i ∈ l)

/-- All admissible lists give the same forward map. -/
@[simp] theorem equivAddCorrectionOfList_apply (x : ∀ i, E i) :
    hf.equivAddCorrectionOfList hl hs hall x = x + f x := (rfl)

/-- The inverse follows exactly the prescribed order, including the ordering of ties. -/
@[simp] theorem equivAddCorrectionOfList_symm_apply (y : ∀ i, E i) :
    (hf.equivAddCorrectionOfList hl hs hall).symm y = forwardSubstitute f l y := (rfl)

end Inversion

section Finite

variable [LinearOrder β] [Fintype ι] (rank : ι → β)

/-- A list containing every coordinate once in nondecreasing rank. -/
def order : List ι :=
  Finset.univ.toList.insertionSort fun i j ↦ rank i ≤ rank j

theorem order_nodup : (order rank).Nodup :=
  (List.perm_insertionSort _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem order_pairwise : (order rank).Pairwise fun i j ↦ rank i ≤ rank j :=
  List.pairwise_insertionSort (Function.onFun (· ≤ ·) rank) _

@[simp] theorem mem_order (i : ι) : i ∈ order rank := by
  simp [order]

@[simp] theorem length_order : (order rank).length = Fintype.card ι := by
  simp [order]

variable {rank} [DecidableEq ι] [∀ i, AddGroup (E i)] {f : (∀ i, E i) → (∀ i, E i)}
  (hf : DependsOnLowerRanks rank f)

/-- Addition of a strictly triangular map on a finite product is an equivalence. -/
def equivAddCorrection : (∀ i, E i) ≃ (∀ i, E i) :=
  hf.equivAddCorrectionOfList (order_nodup rank) (order_pairwise rank) (mem_order rank)

@[simp] theorem equivAddCorrection_apply (x : ∀ i, E i) :
    hf.equivAddCorrection x = x + f x := (rfl)

theorem equivAddCorrection_symm_apply (y : ∀ i, E i) :
    hf.equivAddCorrection.symm y = forwardSubstitute f (order rank) y := (rfl)

end Finite

end DependsOnLowerRanks

end TauCeti
