/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import TauCeti.Combinatorics.SetFamily.Sunflower
import Mathlib.Data.Fintype.BigOperators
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
* The transversals of disjoint blocks. The sets with one element in each of the blocks `{i} × α`
  (`TauCeti.Examples.Sunflower.transversals`) number `n ^ k` for `k` blocks of `n` elements, and a
  sunflower of at least two of them has at most `n` members
  (`TauCeti.Examples.Sunflower.card_le_of_isSunflower_of_subset_transversals`). So `k` blocks of
  `p - 1` elements give `(p - 1) ^ k` sets with `k` elements each and no sunflower with `p`
  members, for `p ≥ 2`; for `k = 2` and `p = 3` these are four sets, below the bound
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

section Transversals

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-- The transversal of the disjoint blocks `{i} × α` chosen by `f`: the set of the pairs
`(i, f i)`, which has one element in each block. -/
def transversal (f : ι → α) : Finset (ι × α) := univ.image fun i ↦ (i, f i)

@[simp]
theorem mem_transversal {f : ι → α} {x : ι × α} : x ∈ transversal f ↔ f x.1 = x.2 := by
  simp only [transversal, mem_image, mem_univ, true_and]
  exact ⟨by rintro ⟨i, rfl⟩; rfl, fun h ↦ ⟨x.1, Prod.ext rfl h⟩⟩

theorem transversal_injective : Function.Injective (transversal : (ι → α) → Finset (ι × α)) :=
  fun f g h ↦ funext fun i ↦ by
    have hi : (i, f i) ∈ transversal g := h ▸ mem_transversal.mpr rfl
    exact (mem_transversal.mp hi).symm

@[simp]
theorem transversal_inj {f g : ι → α} : transversal f = transversal g ↔ f = g :=
  transversal_injective.eq_iff

/-- A transversal has one element for each block. -/
@[simp]
theorem card_transversal (f : ι → α) : #(transversal f) = Fintype.card ι := by
  rw [transversal, card_image_of_injective _ fun i j h ↦ congrArg Prod.fst h, card_univ]

variable [Fintype α]

variable (ι α) in
/-- The transversals of the disjoint blocks `{i} × α`, for `i : ι`: the sets with exactly one
element in each block. -/
def transversals : Finset (Finset (ι × α)) := univ.image transversal

@[simp]
theorem mem_transversals {A : Finset (ι × α)} :
    A ∈ transversals ι α ↔ ∃ f : ι → α, transversal f = A := by
  simp [transversals]

/-- With `k` blocks of `n` elements each there are `n ^ k` transversals. -/
@[simp]
theorem card_transversals : #(transversals ι α) = Fintype.card α ^ Fintype.card ι := by
  rw [transversals, card_image_of_injective _ transversal_injective, card_univ, Fintype.card_fun]

/-- A sunflower with at least two members, all of them transversals of blocks of `n` elements, has
at most `n` members: two members that agree on a block have their common element of that block in
the kernel, so all members agree there, and distinct transversals cannot agree on every block. -/
theorem card_le_of_isSunflower_of_subset_transversals {S : Finset (Finset (ι × α))}
    (hS : S.IsSunflower) (hSt : S ⊆ transversals ι α) (hS1 : 1 < #S) : #S ≤ Fintype.card α := by
  by_contra! hlt
  obtain ⟨Y, hY⟩ := isSunflower_iff.mp hS
  set T : Finset (ι → α) := {f | transversal f ∈ S} with hT
  have hTS : T.image transversal = S := by
    ext A
    simp only [mem_image, hT, mem_filter, mem_univ, true_and]
    refine ⟨by rintro ⟨f, hf, rfl⟩; exact hf, fun hA ↦ ?_⟩
    obtain ⟨f, rfl⟩ := mem_transversals.mp (hSt hA)
    exact ⟨f, hA, rfl⟩
  have hcard : #T = #S := by rw [← hTS, card_image_of_injective _ transversal_injective]
  have hmem : ∀ f ∈ T, transversal f ∈ S := fun f hf ↦ (mem_filter.mp hf).2
  -- On each block, two members agree by the pigeonhole principle, and then all of them do.
  have hagree : ∀ i, ∃ a, ∀ f ∈ T, f i = a := by
    intro i
    obtain ⟨u, hu, v, hv, huv, huvi⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := T) (t := univ) (f := fun f : ι → α ↦ f i) (by rw [card_univ]; omega)
      fun _ _ ↦ mem_univ _
    have hiY : (i, u i) ∈ Y := by
      rw [← hY _ (hmem u hu) _ (hmem v hv) (transversal_injective.ne huv)]
      exact mem_inter.mpr ⟨mem_transversal.mpr rfl, mem_transversal.mpr huvi.symm⟩
    refine ⟨u i, fun f hf ↦ ?_⟩
    obtain ⟨g, hg, hgf⟩ := exists_mem_ne (hcard ▸ hS1) f
    rw [← hY _ (hmem f hf) _ (hmem g hg) (transversal_injective.ne hgf.symm)] at hiY
    exact mem_transversal.mp (mem_inter.mp hiY).1
  have hT1 : #T ≤ 1 := card_le_one.mpr fun f hf g hg ↦ funext fun i ↦ by
    obtain ⟨a, ha⟩ := hagree i
    rw [ha f hf, ha g hg]
  omega

/-- The transversals of blocks of `p - 1` elements contain no sunflower with `p` members, for
`p ≥ 2`. -/
theorem not_exists_isSunflower_subset_transversals {p : ℕ} (hp : 2 ≤ p)
    (hα : Fintype.card α = p - 1) :
    ¬∃ S ⊆ transversals ι α, #S = p ∧ S.IsSunflower := by
  rintro ⟨S, hSt, hSp, hS⟩
  have := card_le_of_isSunflower_of_subset_transversals hS hSt (by omega)
  omega

-- Taking one element from each of `k` disjoint blocks of `p - 1` elements gives `(p - 1) ^ k`
-- sets with `k` elements each and without a sunflower with `p` members. Their number is at most
-- the bound `k! (p - 1) ^ k` of the sunflower lemma, so the lemma does not apply to them.
example {k p : ℕ} (hp : 2 ≤ p) :
    (∀ A ∈ transversals (Fin k) (Fin (p - 1)), #A ≤ k) ∧
      #(transversals (Fin k) (Fin (p - 1))) = (p - 1) ^ k ∧
      #(transversals (Fin k) (Fin (p - 1))) ≤ k ! * (p - 1) ^ k ∧
      ¬∃ S ⊆ transversals (Fin k) (Fin (p - 1)), #S = p ∧ S.IsSunflower := by
  refine ⟨fun A hA ↦ ?_, by simp, ?_,
    not_exists_isSunflower_subset_transversals hp (by simp)⟩
  · obtain ⟨f, rfl⟩ := mem_transversals.mp hA
    simp
  · rw [card_transversals]
    simpa using Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)

-- For `k = 2` and `p = 3` these are four sets, below the bound `2! (3 - 1) ^ 2 = 8`.
example : #(transversals (Fin 2) (Fin 2)) = 4 ∧ 4 < 2 ! * (3 - 1) ^ 2 := by
  simp [Nat.factorial]

end Transversals

end TauCeti.Examples.Sunflower
