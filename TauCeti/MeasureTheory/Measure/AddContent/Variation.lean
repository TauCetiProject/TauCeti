/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.AddContent.Basic
import Mathlib.Tactic.Linarith

/-! # Variations of bounded real additive contents -/

public section

open Set

namespace MeasureTheory.AddContent

variable {α : Type*} (lam : AddContent ℝ (univ : Set (Set α))) {B : ℝ}

/-- The supremum of the values on subsets. The variation below uses it for bounded contents. -/
private noncomputable def positiveVariationValue (A : Set α) : ℝ := sSup (lam '' {S | S ⊆ A})

private theorem le_positiveVariationValue (hB : BddAbove (range lam)) {A S : Set α}
    (h : S ⊆ A) : lam S ≤ positiveVariationValue lam A :=
  le_csSup (hB.mono (by rintro _ ⟨T, -, rfl⟩; exact mem_range_self T)) ⟨S, h, rfl⟩

private theorem positiveVariationValue_le {A : Set α} {c : ℝ}
    (h : ∀ S ⊆ A, lam S ≤ c) : positiveVariationValue lam A ≤ c :=
  csSup_le ⟨_, ∅, empty_subset A, rfl⟩ (by rintro _ ⟨S, hS, rfl⟩; exact h S hS)

private theorem positiveVariationValue_union (hB : BddAbove (range lam))
    {S T : Set α} (hST : Disjoint S T) :
    positiveVariationValue lam (S ∪ T) = positiveVariationValue lam S +
      positiveVariationValue lam T := by
  have hne : ∀ A : Set α, (lam '' {B | B ⊆ A}).Nonempty := fun A =>
    ⟨_, ∅, empty_subset A, rfl⟩
  apply le_antisymm
  · refine csSup_le (hne _) ?_
    rintro _ ⟨U, hU, rfl⟩
    have hsplit : U = (U ∩ S) ∪ (U ∩ T) := by
      rw [← inter_union_distrib_left, inter_eq_left.2 hU]
    rw [hsplit, addContent_union isSetRing_univ (mem_univ _) (mem_univ _)
      (hST.mono Set.inter_subset_right Set.inter_subset_right)]
    exact add_le_add (le_positiveVariationValue lam hB Set.inter_subset_right)
      (le_positiveVariationValue lam hB Set.inter_subset_right)
  · have h1 : ∀ U, U ⊆ S → ∀ V, V ⊆ T → lam U + lam V ≤ positiveVariationValue lam (S ∪ T) := by
      intro U hU V hV
      rw [← addContent_union isSetRing_univ (mem_univ _) (mem_univ _) (hST.mono hU hV)]
      exact le_positiveVariationValue lam hB (union_subset_union hU hV)
    have h2 : positiveVariationValue lam S ≤
        positiveVariationValue lam (S ∪ T) - positiveVariationValue lam T := by
      refine csSup_le (hne _) ?_
      rintro _ ⟨U, hU, rfl⟩
      have : positiveVariationValue lam T ≤ positiveVariationValue lam (S ∪ T) - lam U := by
        refine csSup_le (hne _) ?_
        rintro _ ⟨V, hV, rfl⟩
        linarith [h1 U hU V hV]
      linarith
    linarith

/-- The nonnegative content given by the supremum of a bounded real content over subsets. -/
noncomputable def positiveVariation (hB : BddAbove (range lam)) :
    AddContent ℝ (univ : Set (Set α)) :=
  isSetRing_univ.addContent_of_union (positiveVariationValue lam)
    (le_antisymm (positiveVariationValue_le lam (fun S hS => by
      rw [subset_empty_iff.1 hS, addContent_empty]))
      (by simpa using le_positiveVariationValue lam hB (empty_subset (∅ : Set α))))
    (fun _ _ h => positiveVariationValue_union lam hB h)

/-- The positive variation evaluates to the supremum of values over subsets. -/
theorem positiveVariation_apply (hB : BddAbove (range lam)) (A : Set α) :
    positiveVariation lam hB A = sSup (lam '' {S | S ⊆ A}) := by rfl

/-- The positive variation is bounded above by each upper bound on the subsets. -/
theorem positiveVariation_le (hB : BddAbove (range lam)) {A : Set α} {c : ℝ}
    (h : ∀ S ⊆ A, lam S ≤ c) : positiveVariation lam hB A ≤ c := by
  rw [positiveVariation_apply]
  exact positiveVariationValue_le lam h

/-- Each subset value is bounded by the positive variation. -/
theorem le_positiveVariation (hB : BddAbove (range lam)) {S A : Set α} (h : S ⊆ A) :
    lam S ≤ positiveVariation lam hB A := by
  rw [positiveVariation_apply]
  exact le_positiveVariationValue lam hB h

/-- Positive variation is nonnegative. -/
theorem positiveVariation_nonneg (hB : BddAbove (range lam)) (A : Set α) :
    0 ≤ positiveVariation lam hB A := by
  simpa using le_positiveVariation lam hB (empty_subset A)

/-- Positive variation is monotone. -/
theorem positiveVariation_monotone (hB : BddAbove (range lam)) :
    Monotone (positiveVariation lam hB) :=
  fun _ _ h => addContent_mono_of_nonneg isSetRing_univ
    (fun A _ => positiveVariation_nonneg lam hB A) (mem_univ _) (mem_univ _) h

/-- An absolute bound also bounds each value of the content from above. -/
theorem apply_le_of_abs_apply_le (hB : ∀ S, |lam S| ≤ B) (S : Set α) :
    lam S ≤ B :=
  (le_abs_self _).trans (hB S)

/-- A uniform absolute bound bounds the range of the content from above. -/
theorem bddAbove_range_of_abs_apply_le (hB : ∀ S, |lam S| ≤ B) :
    BddAbove (range lam) :=
  ⟨B, by rintro _ ⟨S, rfl⟩; exact apply_le_of_abs_apply_le lam hB S⟩

/-- A real content is bounded above if its absolute values are bounded above. -/
theorem bddAbove_range_of_abs_bddAbove_range
    (hB : BddAbove (range fun S => |lam S|)) : BddAbove (range lam) := by
  obtain ⟨b, hb⟩ := hB
  exact bddAbove_range_of_abs_apply_le lam (fun S => hb (mem_range_self S))

/-- The negation of a real content is bounded above if the absolute values are bounded above. -/
theorem bddAbove_range_neg_of_abs_bddAbove_range
    (hB : BddAbove (range fun S => |lam S|)) : BddAbove (range (-lam)) := by
  apply bddAbove_range_of_abs_bddAbove_range
  simpa only [neg_apply, abs_neg] using hB

/-- The negative variation of a bounded real content is the positive variation of its negation. -/
noncomputable def negativeVariation (hB : BddAbove (range (-lam))) :
    AddContent ℝ (univ : Set (Set α)) :=
  positiveVariation (-lam) hB

/-- The negative variation is the supremum of the negated values over subsets. -/
theorem negativeVariation_apply (hB : BddAbove (range (-lam))) (A : Set α) :
    negativeVariation lam hB A = sSup ((-lam) '' {S | S ⊆ A}) :=
  positiveVariation_apply _ _ _

/-- An upper bound for the negated subset values bounds the negative variation. -/
theorem negativeVariation_le (hB : BddAbove (range (-lam))) {A : Set α} {c : ℝ}
    (h : ∀ S ⊆ A, -lam S ≤ c) : negativeVariation lam hB A ≤ c :=
  positiveVariation_le _ _ fun S hS => by simpa only [neg_apply] using h S hS

/-- The negative variation is nonnegative. -/
theorem negativeVariation_nonneg (hB : BddAbove (range (-lam))) (A : Set α) :
    0 ≤ negativeVariation lam hB A :=
  positiveVariation_nonneg _ _ A

/-- The negative of a subset value is bounded by the negative variation. -/
theorem neg_le_negativeVariation (hB : BddAbove (range (-lam))) {S A : Set α} (h : S ⊆ A) :
    -lam S ≤ negativeVariation lam hB A := by
  simpa only [negativeVariation, neg_apply] using le_positiveVariation (-lam)
    hB h

/-- The negative variation is monotone. -/
theorem negativeVariation_monotone (hB : BddAbove (range (-lam))) :
    Monotone (negativeVariation lam hB) :=
  positiveVariation_monotone _ _

/-- Total variation is the sum of the positive and negative variations. -/
noncomputable def totalVariation (hB : BddAbove (range fun S => |lam S|)) :
    AddContent ℝ (univ : Set (Set α)) :=
  positiveVariation lam (bddAbove_range_of_abs_bddAbove_range lam hB) +
    negativeVariation lam (bddAbove_range_neg_of_abs_bddAbove_range lam hB)

/-- The total variation decomposes as the sum of the positive and negative variations. -/
theorem totalVariation_eq_add (hB : BddAbove (range fun S => |lam S|)) :
    totalVariation lam hB =
      positiveVariation lam (bddAbove_range_of_abs_bddAbove_range lam hB) +
        negativeVariation lam (bddAbove_range_neg_of_abs_bddAbove_range lam hB) := by
  rw [totalVariation]

/-- Evaluate the total variation as the sum of the two suprema over subsets. -/
theorem totalVariation_apply (hB : BddAbove (range fun S => |lam S|)) (A : Set α) :
    totalVariation lam hB A = sSup (lam '' {S | S ⊆ A}) + sSup ((-lam) '' {S | S ⊆ A}) := by
  rw [totalVariation_eq_add, add_apply, positiveVariation_apply, negativeVariation_apply]

/-- Total variation is nonnegative. -/
theorem totalVariation_nonneg (hB : BddAbove (range fun S => |lam S|)) (A : Set α) :
    0 ≤ totalVariation lam hB A := by
  rw [totalVariation_eq_add, add_apply]
  exact add_nonneg (positiveVariation_nonneg _ _ A) (negativeVariation_nonneg _ _ A)

/-- Total variation is monotone. -/
theorem totalVariation_monotone (hB : BddAbove (range fun S => |lam S|)) :
    Monotone (totalVariation lam hB) :=
  fun _ _ h => addContent_mono_of_nonneg isSetRing_univ
    (fun A _ => totalVariation_nonneg lam hB A) (mem_univ _) (mem_univ _) h

/-- A uniform absolute bound controls total variation by twice that bound. -/
theorem totalVariation_le (hB : BddAbove (range fun S => |lam S|))
    (h : ∀ S, |lam S| ≤ B) (A : Set α) : totalVariation lam hB A ≤ 2 * B := by
  rw [totalVariation_eq_add, add_apply, two_mul]
  exact add_le_add (positiveVariation_le _ _ fun S _ => (le_abs_self _).trans (h S))
    (negativeVariation_le _ _ fun S _ => (neg_le_abs _).trans (h S))

/-- The absolute value of a content is bounded by its total variation. -/
theorem abs_le_totalVariation (hB : BddAbove (range fun S => |lam S|)) (A : Set α) :
    |lam A| ≤ totalVariation lam hB A := by
  rw [abs_le, totalVariation_eq_add, add_apply]
  have hn := (neg_le_negativeVariation lam (bddAbove_range_neg_of_abs_bddAbove_range lam hB)
    (le_refl A)).trans
      (le_add_of_nonneg_left (positiveVariation_nonneg lam
        (bddAbove_range_of_abs_bddAbove_range lam hB) A))
  exact ⟨by linarith only [hn], (le_positiveVariation lam _ (le_refl A)).trans
    (le_add_of_nonneg_right (negativeVariation_nonneg lam _ A))⟩

end MeasureTheory.AddContent
