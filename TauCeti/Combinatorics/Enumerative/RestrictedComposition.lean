/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Combinatorics.Enumerative.Composition
import TauCeti.Combinatorics.Enumerative.Composition.FirstPart

/-!
# Restricted composition counts

Using Mathlib’s `Composition`, `TauCeti.restrictedCompositionCount` counts the compositions
of an integer weight whose parts are strictly below a given bound.
Splitting off the first part gives the recurrence
`TauCeti.restrictedCompositionCount_eq_sum_of_ne_zero`.

## References

* T. Ngo Dac, *On Zagier-Hoffman’s conjectures in positive characteristic*, Ann. of Math.
  194 (2021), 361–392, HAL hal-03298790v1, Conjecture 1.5 and the remark after it, p. 3.
-/

public section

namespace TauCeti

/-- The number of compositions of `w` with every part less than `q`, extended by zero to
negative weights. This is the sequence `c(w)` from the cited remark after Conjecture 1.5. -/
noncomputable def restrictedCompositionCount (q : ℕ) (w : ℤ) : ℕ :=
  Nat.card {c : Composition w.toNat // 0 ≤ w ∧ ∀ i ∈ c.blocks, i < q}

/-- At a natural weight `n`, the count is the cardinality of the compositions of `n`
whose parts are strictly below `q`. -/
@[simp] theorem restrictedCompositionCount_natCast (q n : ℕ) :
    restrictedCompositionCount q (n : ℤ) =
      Nat.card {c : Composition n // ∀ i ∈ c.blocks, i < q} := by
  rw [restrictedCompositionCount]
  simp only [Int.toNat_natCast, Int.natCast_nonneg, true_and]

/-- At a natural weight `n`, the count is the size of the finite enumeration filtered
to compositions whose parts are strictly below `q`. -/
theorem restrictedCompositionCount_natCast_eq_card_filter (q n : ℕ) :
    restrictedCompositionCount q (n : ℤ) =
      (Finset.univ.filter fun c : Composition n => ∀ i ∈ c.blocks, i < q).card := by
  rw [restrictedCompositionCount_natCast, Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype _ (fun c => by simp)

/-- The empty composition is the unique composition of weight zero for every bound `q`. -/
@[simp] theorem restrictedCompositionCount_zero (q : ℕ) : restrictedCompositionCount q 0 = 1 := by
  rw [restrictedCompositionCount, Nat.card_eq_one_iff_exists]
  refine ⟨⟨Composition.ones 0, le_rfl, ?_⟩, ?_⟩
  · simp
  · exact fun c => Subtype.ext (Subsingleton.elim (α := Composition 0) _ _)

/-- There are no compositions of a negative weight `w`. -/
@[simp] theorem restrictedCompositionCount_of_neg (q : ℕ) {w : ℤ} (hw : w < 0) :
    restrictedCompositionCount q w = 0 := by
  rw [restrictedCompositionCount]
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun c => (not_le_of_gt hw) c.property.1⟩)

/-- For a nonzero weight `w`, sum the counts of tails over all first parts `i` with `0 < i < q`.
First parts larger than `w` contribute zero. -/
theorem restrictedCompositionCount_eq_sum_of_ne_zero (q : ℕ) {w : ℤ} (hw : w ≠ 0) :
    restrictedCompositionCount q w =
      ∑ i ∈ Finset.Ioo 0 q, restrictedCompositionCount q (w - (i : ℤ)) := by
  rcases lt_or_ge w 0 with hneg | hnn
  · rw [restrictedCompositionCount_of_neg q hneg]
    exact (Finset.sum_eq_zero fun i _ ↦ restrictedCompositionCount_of_neg q (by omega)).symm
  lift w to ℕ using hnn
  rw [restrictedCompositionCount_natCast_eq_card_filter, Finset.card_filter,
    Composition.sum_eq_sum_Icc_sum (by exact_mod_cast hw) _
      (fun k β ↦ if k < q ∧ ∀ i ∈ β.blocks, i < q then 1 else 0)
      fun α k β h ↦ by simp only [h, List.forall_mem_cons]]
  calc
    _ = ∑ k ∈ Finset.Icc 1 w with k < q, restrictedCompositionCount q (w - (k : ℤ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      split_ifs with hkq
      · rw [← Nat.cast_sub hk.2, restrictedCompositionCount_natCast_eq_card_filter,
          Finset.card_filter]
        simp [hkq]
      · simp [hkq]
    _ = ∑ i ∈ Finset.Ioo 0 q with i ≤ w, restrictedCompositionCount q (w - (i : ℤ)) :=
      Finset.sum_congr (by ext; simp; omega) fun _ _ ↦ rfl
    _ = _ := Finset.sum_filter_of_ne fun i _ h ↦ by
      by_contra hi
      exact h (restrictedCompositionCount_of_neg q (by omega))

end TauCeti
