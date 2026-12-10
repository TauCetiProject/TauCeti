/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.Sunflower
import Mathlib.Data.Fintype.Powerset

/-!
# Examples of sunflowers

These examples exercise `Finset.IsSunflower` and the sunflower lemma
`Finset.exists_isSunflower_of_lt_card`, which says that a family of more than `k! (p - 1) ^ k`
sets with at most `k` elements each contains a sunflower with `p` members.

* Three pairwise disjoint sets form a sunflower, with empty kernel, while the sets `{1, 2}`,
  `{1, 3}`, `{2, 3}` do not: their pairwise intersections `{1}`, `{2}`, `{3}` differ.
* The strict inequality in the lemma is needed. For `k = 1` and `p = 3` the family `{1}`, `{2}`
  has `2 = 1! (3 - 1) ^ 1` members and no three members at all.
* The bound is attained for `k = 1`. Sets with at most one element form a sunflower, since
  distinct ones are disjoint, so with more than `p - 1` of them any `p` form a sunflower; and for
  `p ≥ 1` the `p - 1 = 1! (p - 1) ^ 1` one-element sets `{0}, …, {p - 2}` have no `p` members at
  all.
* The transversals of disjoint blocks. The four sets with one element in each of the blocks
  `{0, 1}` and `{2, 3}` (`TauCeti.Examples.Sunflower.transversals`) have two elements each and
  contain no sunflower with three members: here `k = 2` and `p = 3`, and four is below the bound
  `2! (3 - 1) ^ 2 = 8`.

## References

* Ryan Alweiss, Shachar Lovett, Kewen Wu and Jiapeng Zhang, *Improved bounds for the sunflower
  lemma*, arXiv:1908.08483, §1.
-/

public section

open Finset
open scoped Nat

namespace TauCeti.Examples.Sunflower

variable {β : Type*} [DecidableEq β]

/-! ### Sunflowers and a family that is not one -/

-- Three pairwise disjoint sets form a sunflower; its kernel is empty.
example {A B C : Finset β} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ({A, B, C} : Finset (Finset β)).IsSunflower :=
  isSunflower_of_pairwiseDisjoint <| by
    simp [Set.PairwiseDisjoint, Set.pairwise_insert, Function.onFun, hAB, hAC, hBC, hAB.symm,
      hAC.symm, hBC.symm]

-- The sets `{1, 2}`, `{1, 3}`, `{2, 3}` do not: the first meets the other two in `{1}` and in
-- `{2}`.
example : ¬({{1, 2}, {1, 3}, {2, 3}} : Finset (Finset ℕ)).IsSunflower := by
  intro h
  obtain ⟨Y, hY⟩ := isSunflower_iff.mp h
  have h₁ : ({1, 2} : Finset ℕ) ∩ {1, 3} = Y := hY _ (by simp) _ (by simp) (by decide)
  have h₂ : ({1, 2} : Finset ℕ) ∩ {2, 3} = Y := hY _ (by simp) _ (by simp) (by decide)
  exact absurd (h₁.trans h₂.symm) (by decide)

/-! ### The strict inequality is needed -/

-- For `k = 1` and `p = 3`, the family `{1}`, `{2}` of sets with one element has exactly
-- `1! (3 - 1) ^ 1` members.
example : (∀ A ∈ ({{1}, {2}} : Finset (Finset ℕ)), #A ≤ 1) ∧
    #({{1}, {2}} : Finset (Finset ℕ)) = 1 ! * (3 - 1) ^ 1 := by
  decide

-- It has no three members, so it contains no sunflower with three members.
example : ¬∃ S ⊆ ({{1}, {2}} : Finset (Finset ℕ)), #S = 3 ∧ S.IsSunflower := by
  rintro ⟨S, hS, hS3, -⟩
  have := card_le_card hS
  simp at this
  omega

/-! ### The bound is attained for sets with at most one element -/

-- A family of sets with at most one element is a sunflower, since distinct sets with at most one
-- element are disjoint.
example {S : Finset (Finset β)} (hS : ∀ A ∈ S, #A ≤ 1) : S.IsSunflower :=
  isSunflower_of_pairwiseDisjoint fun A hA B hB hAB ↦ by
    rw [Function.onFun, disjoint_left]
    intro a haA haB
    refine hAB (ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩)
    · rwa [card_le_one_iff.mp (hS A hA) hx haA]
    · rwa [card_le_one_iff.mp (hS B hB) hx haB]

-- For `p ≥ 1`, the one-element subsets of `{0, …, p - 2}` are `1! (p - 1) ^ 1` sets with one
-- element, and they have no `p` members at all.
example {p : ℕ} (hp : 1 ≤ p) :
    (∀ A ∈ powersetCard 1 (range (p - 1)), #A ≤ 1) ∧
      #(powersetCard 1 (range (p - 1))) = 1 ! * (p - 1) ^ 1 ∧
      ¬∃ S ⊆ powersetCard 1 (range (p - 1)), #S = p ∧ S.IsSunflower := by
  refine ⟨fun A hA ↦ (mem_powersetCard.mp hA).2.le, by simp, ?_⟩
  rintro ⟨S, hS, hSp, -⟩
  have := card_le_card hS
  simp at this
  omega

/-! ### The transversals of disjoint blocks -/

/-- The four sets with one element in each of the blocks `{0, 1}` and `{2, 3}`. -/
def transversals : Finset (Finset (Fin 4)) := {{0, 2}, {0, 3}, {1, 2}, {1, 3}}

-- They are four sets with two elements each, and four is at most `2! (3 - 1) ^ 2 = 8`, so the
-- sunflower lemma with `k = 2` and `p = 3` does not apply to them.
example : #transversals = 4 ∧ (∀ A ∈ transversals, #A ≤ 2) ∧ #transversals ≤ 2 ! * (3 - 1) ^ 2 := by
  decide

-- They contain no sunflower with three members.
example : ¬∃ S ⊆ transversals, #S = 3 ∧ S.IsSunflower := by
  simp only [isSunflower_iff, ← mem_powerset]
  decide

end TauCeti.Examples.Sunflower
