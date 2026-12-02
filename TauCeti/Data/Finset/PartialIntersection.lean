/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find

/-!
# Weighted partial intersections

Choose at most one constraint at each index in a finite set. One can retain at least the
original mass after weighting by a factor `r` per chosen constraint, with no single
extension increasing the weighted mass. The labels at each index need not be finite:
only the number of occupied indices is maximized.

The selection argument is inspired by `New.Filling.sum_secondMoment_le` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/MomentBounds.lean).
-/

public section

open scoped BigOperators

namespace Finset

variable {ι α : Type*} {D : ι → Type*}

open Classical in
/-- The points in `s` lying in every constraint selected by `v`. An index assigned `none`
places no restriction. -/
noncomputable def partialIntersection (s : Finset α) (A : (i : ι) → D i → Finset α)
    (v : (i : ι) → Option (D i)) : Finset α :=
  s.filter fun x ↦ ∀ i d, v i = some d → x ∈ A i d

/-- A point in the ambient finset survives exactly when it satisfies all selected constraints. -/
@[simp] theorem mem_partialIntersection {s : Finset α} {A : (i : ι) → D i → Finset α}
    {v : (i : ι) → Option (D i)} {x : α} :
    x ∈ s.partialIntersection A v ↔ x ∈ s ∧ ∀ i d, v i = some d → x ∈ A i d := by
  classical
  exact mem_filter

/-- With no constraints the partial intersection is the whole ambient finset. -/
@[simp] theorem partialIntersection_none (s : Finset α) (A : (i : ι) → D i → Finset α) :
    s.partialIntersection A (fun _ ↦ none) = s := by
  ext x
  simp

open Classical in
/-- Assigning a label at a previously unassigned index intersects with that one new constraint. -/
@[simp] theorem partialIntersection_update_none (s : Finset α) (A : (i : ι) → D i → Finset α)
    {v : (i : ι) → Option (D i)} {i : ι} (hi : v i = none) (d : D i) :
    s.partialIntersection A (Function.update v i (some d)) = s.partialIntersection A v ∩ A i d := by
  ext x
  simp only [mem_partialIntersection, mem_inter]
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨⟨hs, fun j e hj ↦ ?_⟩, h i d (Function.update_self i _ _)⟩
    by_cases hji : j = i
    · subst j
      simp [hi] at hj
    · exact h j e (by rwa [Function.update_of_ne hji])
  · rintro ⟨⟨hs, h⟩, hd⟩
    refine ⟨hs, fun j e hj ↦ ?_⟩
    by_cases hji : j = i
    · subst j
      simpa using (Option.some.inj ((Function.update_self i _ _).symm.trans hj) ▸ hd)
    · exact h j e (by rwa [Function.update_of_ne hji] at hj)

open Classical in
/-- Select a partial intersection with scaled mass at least the ambient mass. The mass of any
single extension, multiplied by `r`, is no larger than the mass before extension.
The weights may be signed, and `r` may be zero. -/
theorem exists_partialIntersection_sum_le {R : Type*} [Semiring R] [LinearOrder R]
    [IsOrderedRing R] [Fintype ι] (s : Finset α)
    (A : (i : ι) → D i → Finset α) (β : α → R) {r : R} (hr : 0 ≤ r) :
    ∃ v : (i : ι) → Option (D i),
      (∑ x ∈ s, β x) ≤ r ^ #{i | (v i).isSome} * ∑ x ∈ s.partialIntersection A v, β x ∧
      ∀ i, v i = none → ∀ d,
        r * (∑ x ∈ s.partialIntersection A v ∩ A i d, β x) ≤
          ∑ x ∈ s.partialIntersection A v, β x := by
  let count (v : (i : ι) → Option (D i)) := #{i | (v i).isSome}
  let good (n : ℕ) := ∃ v, count v = n ∧
    (∑ x ∈ s, β x) ≤ r ^ n * ∑ x ∈ s.partialIntersection A v, β x
  have hzero : good 0 := ⟨fun _ ↦ none, by simp [count], by simp⟩
  let n := Nat.findGreatest good (Fintype.card ι)
  obtain ⟨v, hv, hmass⟩ : good n := Nat.findGreatest_spec (Nat.zero_le _) hzero
  refine ⟨v, by simpa only [count, ← hv] using hmass, fun i hi d ↦ ?_⟩
  by_contra! h
  let v' := Function.update v i (some d)
  have hcount : count v' = n + 1 := by
    have heq : (univ.filter fun j ↦ (v' j).isSome) =
        insert i (univ.filter fun j ↦ (v j).isSome) := by
      ext j
      by_cases hj : j = i
      · subst j; simp [v']
      · simp [v', hj]
    have hcard := congrArg (Finset.card : Finset ι → ℕ) heq
    rw [card_insert_of_notMem (by simp [hi])] at hcard
    exact hcard.trans (congrArg (· + 1) hv)
  have hinter : s.partialIntersection A v' = s.partialIntersection A v ∩ A i d :=
    partialIntersection_update_none s A hi d
  have hnext : good (n + 1) := ⟨v', hcount, hmass.trans (by
    rw [hinter, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left h.le (pow_nonneg hr _))⟩
  have hbound : n + 1 ≤ Fintype.card ι := by
    rw [← hcount]
    exact card_le_univ _
  exact (Nat.not_succ_le_self n) (Nat.le_findGreatest hbound hnext)

end Finset
