/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Discrepancy.Star
import Mathlib.Tactic.Linarith
import TauCeti.Data.Finset.Card

/-!
# Stability of star discrepancy

Permutations preserve strict-cut counts. Moving each sample point by at most ε changes
the discrepancy by at most ε. A set of exceptional points can be charged separately.

For a cut shifted beyond the unit interval we use that each empirical proportion lies
between zero and one. This avoids imposing any range condition on the samples.

## References

* Tau Ceti roadmap, *Probabilistic and Metric Number Theory*, §2.7.
-/

public section

open Set
namespace TauCeti

variable {n : ℕ} {x y : Fin n → ℝ} {ε : ℝ}

/-- Star discrepancy belongs to the unit interval, including for the empty sample. -/
theorem starDiscrepancy_bounds (x : Fin n → ℝ) : starDiscrepancy x ∈ Icc (0 : ℝ) 1 :=
  ⟨starDiscrepancy_nonneg x, starDiscrepancy_le_of_forall x fun _ ht ↦
    abs_card_filter_div_sub_le_one x ht⟩

/-- The order of a sample does not affect its star discrepancy. -/
theorem starDiscrepancy_perm (x : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    starDiscrepancy (x ∘ e) = starDiscrepancy x := by
  have he (t : ℝ) : (Finset.univ.filter fun i ↦ (x ∘ e) i < t).card =
      (Finset.univ.filter fun i ↦ x i < t).card := by
    exact Finset.card_equiv e (by simp)
  by_cases hn : n = 0
  · subst n
    simp
  simp only [starDiscrepancy_of_ne_zero _ hn, he]

private noncomputable def propBelow (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ x i < t).card : ℝ) / n

private theorem propBelow_shift (s : Finset (Fin n)) (h : ∀ i ∉ s, |x i - y i| ≤ ε) (t : ℝ) :
    propBelow x t ≤ propBelow y (t + ε) + s.card / (n : ℝ) := by
  unfold propBelow
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_cast
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  by_cases hs : i ∈ s
  · exact Finset.mem_union_right _ hs
  have hx := (Finset.mem_filter.mp hi).2
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by linarith [(abs_le.mp (h i hs)).1]⟩)

private theorem propBelow_le (x : Fin n → ℝ) (hn : n ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    propBelow x t ≤ t + starDiscrepancy x := by
  by_cases hu : t ≤ 1
  · exact sub_le_iff_le_add'.mp (abs_le.mp
      (abs_card_filter_div_sub_le_starDiscrepancy x hn ⟨ht, hu⟩)).2
  have hh : propBelow x t ∈ Icc (0 : ℝ) 1 := by
    simpa only [propBelow,Fintype.card_fin] using
      (Finset.univ.filter fun i ↦ x i < t).card_div_fintype_card_mem_Icc (K := ℝ)
  exact hh.2.trans ((le_of_not_ge hu).trans (le_add_of_nonneg_right (starDiscrepancy_nonneg x)))

private theorem le_propBelow (x : Fin n → ℝ) (hn : n ≠ 0) {t : ℝ} (ht : t ≤ 1) :
    t - starDiscrepancy x ≤ propBelow x t := by
  by_cases hl : 0 ≤ t
  · have hh := (abs_le.mp (abs_card_filter_div_sub_le_starDiscrepancy x hn ⟨hl, ht⟩)).1
    unfold propBelow
    linarith
  exact (sub_nonpos.mpr ((le_of_not_ge hl).trans (starDiscrepancy_nonneg x))).trans
    (by unfold propBelow; positivity)

private theorem perturb_le (s : Finset (Fin n)) (hε : 0 ≤ ε)
    (h : ∀ i ∉ s, |x i - y i| ≤ ε) :
    starDiscrepancy x ≤ starDiscrepancy y + (ε + s.card / (n : ℝ)) := by
  by_cases hn : n = 0
  · subst n
    simpa using hε
  apply starDiscrepancy_le_of_forall
  intro t ht
  change |propBelow x t - t| ≤ _
  have hs := propBelow_shift s (x := y) (y := x)
    (fun i hi ↦ by rw [abs_sub_comm]; exact h i hi) (t - ε)
  rw [sub_add_cancel] at hs
  apply abs_le.mpr
  constructor
  · linarith only [hs, le_propBelow y hn ((sub_le_self t hε).trans ht.2)]
  · linarith only [propBelow_shift s h t, propBelow_le y hn (add_nonneg ht.1 hε)]

/-- If the displacement bound fails only on a given set of indices, the proportion of
those indices bounds the additional change in star discrepancy. -/
theorem starDiscrepancy_perturb_except (s : Finset (Fin n)) (hε : 0 ≤ ε)
    (h : ∀ i ∉ s, |x i - y i| ≤ ε) :
    |starDiscrepancy x - starDiscrepancy y| ≤ ε + s.card / (n : ℝ) := by
  have h' := perturb_le s (x := y) (y := x) hε
    (fun i hi ↦ by rw [abs_sub_comm]; exact h i hi)
  exact abs_le.mpr ⟨by linarith, by linarith [perturb_le s hε h]⟩

/-- Star discrepancy is 1-Lipschitz in the maximum coordinate displacement. -/
theorem starDiscrepancy_perturb (hε : 0 ≤ ε) (h : ∀ i, |x i - y i| ≤ ε) :
    |starDiscrepancy x - starDiscrepancy y| ≤ ε := by
  simpa using starDiscrepancy_perturb_except ∅ hε (fun i _ ↦ h i)

end TauCeti
