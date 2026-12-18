/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Order.Preorder.Chain

/-!
# Sums of indicators along a chain of sets

For a finite chain `𝓕` of sets and positive coefficients `c`, the function
`w = ∑_{F ∈ 𝓕} c_F 1_F` orders the points by how many members of the chain contain them:
`w e ≤ w f` exactly when every member containing `e` contains `f`
(`IsChain.sum_indicator_apply_le_iff`). In particular this order does not depend on the
coefficients.
-/

public section

/-- For a finite chain `𝓕` of sets and positive coefficients `c`, the sum
`w = ∑_{F ∈ 𝓕} c_F 1_F` satisfies `w e ≤ w f` if and only if every member of `𝓕` containing `e`
contains `f`. -/
theorem IsChain.sum_indicator_apply_le_iff {α R : Type*} [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] {𝓕 : Finset (Set α)} {c : Set α → R} {e f : α}
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hc : ∀ F ∈ 𝓕, 0 < c F) :
    (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) e ≤ (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) f ↔
      ∀ F ∈ 𝓕, e ∈ F → f ∈ F := by
  simp only [Finset.sum_apply]
  refine ⟨fun h F hF he ↦ ?_, fun h ↦ Finset.sum_le_sum fun G hG ↦ ?_⟩
  · by_contra hf
    refine h.not_gt (Finset.sum_lt_sum (fun G hG ↦ ?_) ⟨F, hF, by simp [he, hf, hc F hF]⟩)
    by_cases hfG : f ∈ G
    · -- A member of the chain containing `f ∉ F` contains `F`, hence `e`.
      have heG : e ∈ G := (h𝓕.total hG hF).elim (fun hGF ↦ (hf (hGF hfG)).elim) fun hFG ↦ hFG he
      simp [hfG, heG]
    · rw [Set.indicator_of_notMem hfG]
      exact Set.indicator_apply_nonneg fun _ ↦ (hc G hG).le
  · by_cases heG : e ∈ G
    · simp [heG, h G hG heG]
    · rw [Set.indicator_of_notMem heG]
      exact Set.indicator_apply_nonneg fun _ ↦ (hc G hG).le
