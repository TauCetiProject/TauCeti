/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Orbit.Finset
public import TauCeti.GroupTheory.Perm.Partition
import Mathlib.Data.ZMod.QuotientGroup
import TauCeti.GroupTheory.Perm.Cycle.Enumeration

/-!
# Executable full cycle types

This file gives an executable decomposition of a permutation of a finite linearly ordered type.
For a point `i`, `Equiv.Perm.cycleLenOf σ i` counts the points in its cycle. A point is the
canonical representative of its cycle when it is the least point in that cycle, and
`Equiv.Perm.computedCycleType σ` lists `cycleLenOf σ i` over those representatives.

The main theorem `Equiv.Perm.computedCycleType_eq_fullCycleType` identifies this finite search
with `Equiv.Perm.fullCycleType`, the canonical full cycle partition. Thus computations use only
decidable finite predicates, while mathematical statements can continue to use the canonical
partition API.

The basic lemmas on the least point of a cycle are also stated for the greatest point
`Equiv.Perm.cycleMax` and the predicate `Equiv.Perm.IsCycleMax`.

## Main definitions

* `Equiv.Perm.cycleLenOf`: the length of the cycle containing a point, computed as the size of
  its orbit `Finset.orbitFinset {σ} i`.
* `Equiv.Perm.cycleMin`, `Equiv.Perm.cycleMax`: the least and the greatest point of the cycle
  containing a point.
* `Equiv.Perm.IsCycleMin`, `Equiv.Perm.IsCycleMax`: the predicates that a point is the least, or
  the greatest, point of its cycle.
* `Equiv.Perm.computedCycleType`: the multiset of cycle lengths at the cycle minima.

## Main result

* `Equiv.Perm.computedCycleType_eq_fullCycleType`: the computed and canonical full cycle types
  agree.

## References

* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, §1.5.
-/

public section

namespace Equiv.Perm

variable {α : Type*} [Fintype α]

section DecidableEq

variable [DecidableEq α]

/-- A point lies in the computed orbit `Finset.orbitFinset {σ} i` exactly when it lies in the
cycle of `σ` containing `i`. -/
theorem mem_orbitFinset_singleton_iff_sameCycle {σ : Perm α} {i j : α} :
    j ∈ Finset.orbitFinset {σ} i ↔ σ.SameCycle i j := by
  rw [Finset.mem_orbitFinset, Finset.coe_singleton, ← Subgroup.zpowers_eq_closure,
    sameCycle_iff_mem_orbit_zpowers]

/-- The length of the cycle of `σ` containing `i`, computed as the size of the orbit of `i`
under `σ`. -/
@[expose] def cycleLenOf (σ : Perm α) (i : α) : ℕ :=
  (Finset.orbitFinset {σ} i).card

/-- The computed cycle length is positive. -/
@[simp]
theorem cycleLenOf_pos (σ : Perm α) (i : α) :
    0 < σ.cycleLenOf i :=
  Finset.card_pos.mpr ⟨i, Finset.mem_orbitFinset_self _ i⟩

/-- Points in the same cycle have the same computed cycle length. -/
theorem cycleLenOf_eq_of_sameCycle {σ : Perm α} {i j : α}
    (hij : σ.SameCycle i j) : σ.cycleLenOf i = σ.cycleLenOf j := by
  unfold cycleLenOf
  congr 1
  ext k
  simp only [mem_orbitFinset_singleton_iff_sameCycle]
  exact ⟨fun hik => hij.symm.trans hik, fun hjk => hij.trans hjk⟩

/-- The executable cycle length agrees with the abstract minimal period of the point. -/
theorem cycleLenOf_eq_minimalPeriod (σ : Perm α) (i : α) :
    σ.cycleLenOf i = Function.minimalPeriod σ i := by
  have hmem : ∀ j, j ∈ Finset.orbitFinset {σ} i ↔ j ∈ MulAction.orbit (Subgroup.zpowers σ) i :=
    fun j => by
      rw [mem_orbitFinset_singleton_iff_sameCycle,
        sameCycle_iff_mem_orbit_zpowers]
  let _ := Fintype.ofFinset _ hmem
  rw [cycleLenOf, ← Fintype.card_ofFinset _ hmem]
  exact (MulAction.minimalPeriod_eq_card (a := σ) (b := i)).symm

/-- The cycle of a point has length one exactly when the point is fixed. -/
@[simp]
theorem cycleLenOf_eq_one_iff {σ : Perm α} {i : α} :
    σ.cycleLenOf i = 1 ↔ σ i = i := by
  rw [cycleLenOf_eq_minimalPeriod,
    Function.minimalPeriod_eq_one_iff_isFixedPt]
  rfl

end DecidableEq

section LinearOrder

variable [LinearOrder α]

/-- The least point in the cycle of `i`. This is an executable canonical representative. -/
@[to_dual /-- The greatest point in the cycle of `i`. -/]
def cycleMin (σ : Perm α) (i : α) : α :=
  (Finset.orbitFinset {σ} i).min' ⟨i, Finset.mem_orbitFinset_self _ i⟩

/-- The least representative of a cycle belongs to that cycle. -/
@[to_dual /-- The greatest point of a cycle belongs to that cycle. -/]
theorem sameCycle_cycleMin (σ : Perm α) (i : α) :
    σ.SameCycle i (σ.cycleMin i) := by
  exact mem_orbitFinset_singleton_iff_sameCycle.mp (Finset.min'_mem _ _)

/-- The canonical representative is no larger than any point in its cycle. -/
@[to_dual le_cycleMax_of_sameCycle /-- Every point is at most the greatest point of its cycle. -/]
theorem cycleMin_le_of_sameCycle {σ : Perm α} {i j : α}
    (hij : σ.SameCycle i j) : σ.cycleMin i ≤ j :=
  Finset.min'_le _ _ (mem_orbitFinset_singleton_iff_sameCycle.mpr hij)

/-- Two points have the same canonical representative exactly when they lie in the same cycle. -/
@[to_dual (attr := simp)
/-- Two points have the same greatest point in their cycles exactly when they lie in the same
cycle. -/]
theorem cycleMin_eq_cycleMin_iff {σ : Perm α} {i j : α} :
    σ.cycleMin i = σ.cycleMin j ↔ σ.SameCycle i j := by
  constructor
  · intro h
    exact (σ.sameCycle_cycleMin i).trans (h ▸ (σ.sameCycle_cycleMin j).symm)
  · intro hij
    unfold cycleMin
    congr 1
    ext k
    simp only [mem_orbitFinset_singleton_iff_sameCycle]
    exact ⟨fun hik => hij.symm.trans hik, fun hjk => hij.trans hjk⟩

/-- A point is a cycle minimum when it is no larger than every point in its cycle. -/
@[expose, to_dual
/-- A point is a cycle maximum when it is no smaller than every point in its cycle. -/]
def IsCycleMin (σ : Perm α) (i : α) : Prop :=
  ∀ j, σ.SameCycle i j → i ≤ j

@[to_dual]
instance decidableIsCycleMin (σ : Perm α) (i : α) :
    Decidable (σ.IsCycleMin i) := by
  letI : Decidable (∀ j, σ.SameCycle i j → i ≤ j) := inferInstance
  exact decidable_of_iff (∀ j, σ.SameCycle i j → i ≤ j) Iff.rfl

/-- A point is the least point of its cycle exactly when it is its canonical representative. -/
@[to_dual (attr := simp)
/-- A point is the greatest point of its cycle exactly when it is its own cycle maximum. -/]
theorem cycleMin_eq_self_iff {σ : Perm α} {i : α} :
    σ.cycleMin i = i ↔ σ.IsCycleMin i := by
  constructor
  · intro h j hij
    rw [← h]
    exact cycleMin_le_of_sameCycle hij
  · intro hi
    apply le_antisymm
    · exact cycleMin_le_of_sameCycle (SameCycle.refl σ i)
    · apply Finset.le_min'
      intro j hj
      exact hi j (mem_orbitFinset_singleton_iff_sameCycle.mp hj)

/-- A cycle minimum in the cycle of `i` is the canonical representative of `i`. -/
@[to_dual
/-- A cycle maximum in the cycle of `i` is the greatest point of the cycle of `i`. -/]
theorem cycleMin_eq_of_sameCycle_of_isCycleMin {σ : Perm α} {i j : α} (hij : σ.SameCycle i j)
    (hj : σ.IsCycleMin j) : σ.cycleMin i = j :=
  (cycleMin_eq_cycleMin_iff.mpr hij).trans (cycleMin_eq_self_iff.mpr hj)

/-- Taking the cycle minimum is idempotent. -/
@[to_dual (attr := simp) /-- Taking the cycle maximum is idempotent. -/]
theorem cycleMin_cycleMin (σ : Perm α) (i : α) :
    σ.cycleMin (σ.cycleMin i) = σ.cycleMin i := by
  rw [cycleMin_eq_cycleMin_iff]
  exact (σ.sameCycle_cycleMin i).symm

/-- The canonical representative is a cycle minimum. -/
@[to_dual (attr := simp) /-- The greatest point of a cycle is a cycle maximum. -/]
theorem isCycleMin_cycleMin (σ : Perm α) (i : α) :
    σ.IsCycleMin (σ.cycleMin i) :=
  cycleMin_eq_self_iff.mp (σ.cycleMin_cycleMin i)

/-- The image of the cycle-minimum map is exactly the finset of cycle minima. -/
@[to_dual /-- The image of the cycle-maximum map is exactly the finset of cycle maxima. -/]
theorem image_cycleMin (σ : Perm α) :
    Finset.univ.image (cycleMin σ) =
      Finset.univ.filter (IsCycleMin σ) := by
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  exact ⟨fun ⟨j, hj⟩ => hj ▸ σ.isCycleMin_cycleMin j,
    fun hi => ⟨i, cycleMin_eq_self_iff.mpr hi⟩⟩

/-- Sum over a finite linear order by visiting each cycle once, starting at its least point. -/
theorem sum_image_cycleMin {M : Type*} [AddCommMonoid M] (σ : Perm α) (f : α → M) :
    ∑ x ∈ Finset.univ.image σ.cycleMin, ∑ j : Fin (Function.minimalPeriod σ x),
      f ((σ ^ (j : ℕ)) x) = ∑ x, f x := by
  let _ := Fintype.ofFinite (Quotient (SameCycle.setoid σ))
  rw [← σ.sum_quotient_sameCycle_sum_range f]
  symm
  refine Finset.sum_bij (fun q _ => σ.cycleMin q.out)
    (fun _ _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)) ?_ ?_ ?_
  · intro q _ r _ h
    exact q.out_eq.symm.trans ((Quotient.sound (cycleMin_eq_cycleMin_iff.mp h)).trans r.out_eq)
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟦y⟧, Finset.mem_univ _, cycleMin_eq_cycleMin_iff.mpr (σ.sameCycle_out_iff.mpr rfl)⟩
  · intro q _
    rw [Fin.sum_univ_eq_sum_range (fun j => f ((σ ^ j) (σ.cycleMin q.out))),
      sum_range_minimalPeriod, sum_range_minimalPeriod]
    simp only [← cycleMin_eq_cycleMin_iff, cycleMin_cycleMin]

/-- The full cycle type computed by listing the length at the least point of every cycle. -/
@[expose] def computedCycleType (σ : Perm α) : Multiset ℕ :=
  (Finset.univ.filter σ.IsCycleMin).val.map σ.cycleLenOf

/-- The executable cycle decomposition agrees with the canonical full cycle type. -/
@[simp]
theorem computedCycleType_eq_fullCycleType (σ : Perm α) :
    σ.computedCycleType = σ.fullCycleType := by
  rw [computedCycleType,
    fullCycleType_eq_map_card_filter σ σ.cycleMin
    (fun i j => cycleMin_eq_cycleMin_iff.symm),
    ← image_cycleMin (σ := σ)]
  convert Multiset.map_congr (f := cycleLenOf σ)
    (g := fun c : α => (Finset.univ.filter fun x => σ.cycleMin x = c).card)
    (s := (Finset.univ.image (cycleMin σ)).val)
    (t := (Finset.univ.image (cycleMin σ)).val) rfl ?_
  intro i hi
  have hi' : i ∈ Finset.univ.image (cycleMin σ) := Finset.mem_val.mp hi
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hi'
  have hmin : σ.cycleMin i = i := by
    rw [← hk]
    exact σ.cycleMin_cycleMin k
  rw [cycleLenOf]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    mem_orbitFinset_singleton_iff_sameCycle]
  rw [← cycleMin_eq_cycleMin_iff, hmin, eq_comm]

/-- A computed cycle-type table for a finset of permutations gives exactly its set of canonical
full cycle types, including fixed points. -/
theorem image_fullCycleType_eq_of_computedCycleType
    {s : Finset (Perm α)} {t : Finset (Multiset ℕ)}
    (h : s.image computedCycleType = t) :
    fullCycleType '' (s : Set (Perm α)) = (t : Set (Multiset ℕ)) := by
  simpa only [Finset.coe_image, computedCycleType_eq_fullCycleType] using
    congrArg (fun u : Finset (Multiset ℕ) => (u : Set (Multiset ℕ))) h

end LinearOrder

end Equiv.Perm
