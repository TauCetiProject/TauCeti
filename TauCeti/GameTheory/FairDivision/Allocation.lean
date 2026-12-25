/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Union
/-!
# Allocations, bundles and envy-freeness up to one good

For a finite type of goods `α` and any type of players `ι`, an allocation `a : α → ι`
gives player `i` the `bundle` of goods mapped to `i`. For valuations `u i`, the allocation
is envy-free up to one good (`IsEF1`) if, for all `i j`, player `i` values its own bundle at
least as much as `j`'s bundle, or at least as much as `j`'s bundle with some single good removed.
-/
public section
namespace TauCeti.FairDivision
variable {ι α R : Type*}
/-- The bundle of player `i` under the allocation `a`: the goods `a` sends to `i`. -/
def bundle [Fintype α] [DecidableEq ι] (a : α → ι) (i : ι) : Finset α :=
  Finset.univ.filter fun g => a g = i
/-- The bundle of `i` as a filter of the finset of all goods. -/
theorem bundle_def [Fintype α] [DecidableEq ι] (a : α → ι) (i : ι) :
    bundle a i = Finset.univ.filter fun g => a g = i := (rfl)
@[simp, grind =]
theorem mem_bundle [Fintype α] [DecidableEq ι] {a : α → ι} {i : ι} {g : α} :
    g ∈ bundle a i ↔ a g = i := by simp [bundle]
/-- Relabelling players along `σ : ι ≃ κ` gives `k` the old bundle of `σ.symm k`. -/
@[simp]
theorem bundle_equiv_comp [Fintype α] [DecidableEq ι] {κ : Type*} [DecidableEq κ] (σ : ι ≃ κ)
    (a : α → ι) (k : κ) : bundle (σ ∘ a) k = bundle a (σ.symm k) :=
  by ext g; simp [Equiv.eq_symm_apply]
/-- Updating `a` at `g` to `i` adds `g` to the bundle of `i`, and removes `g` from the others. -/
theorem bundle_update [Fintype α] [DecidableEq ι] [DecidableEq α] (a : α → ι) (g : α) (i j : ι) :
    bundle (Function.update a g i) j =
      if i = j then insert g (bundle a j) else (bundle a j).erase g := by
  ext h; by_cases hh : h = g <;> by_cases hij : i = j <;> simp [hh, hij]
/-- Bundles of distinct players are disjoint. -/
theorem disjoint_bundle [Fintype α] [DecidableEq ι] (a : α → ι) {i j : ι} (h : i ≠ j) :
    Disjoint (bundle a i) (bundle a j) :=
  Set.pairwiseDisjoint_filter a Set.univ Finset.univ (Set.mem_univ i) (Set.mem_univ j) h
/-- The bundles of all players cover every good. -/
@[simp]
theorem biUnion_bundle [Fintype α] [DecidableEq ι] [Fintype ι] [DecidableEq α] (a : α → ι) :
    Finset.univ.biUnion (bundle a) = Finset.univ :=
  Finset.biUnion_filter_eq_of_maps_to fun _ _ => Finset.mem_univ _
section
variable [DecidableEq ι] [DecidableEq α]
/-- Envy-freeness up to one good: for all `i` and `j`, either
`u i (bundle a j) ≤ u i (bundle a i)`, or removing some single good from `bundle a j` makes `i`
value it at most as much as `bundle a i` (Caragiannis, Kurokawa, Moulin, Procaccia, Shah and Wang,
*The Unreasonable Fairness of Maximum Nash Welfare*, ACM TEAC 7(3), Article 12, Definition 2.2). -/
def IsEF1 [Fintype α] [LE R] (u : ι → Finset α → R) (a : α → ι) : Prop :=
  ∀ i j, u i (bundle a j) ≤ u i (bundle a i) ∨
    ∃ g ∈ bundle a j, u i ((bundle a j).erase g) ≤ u i (bundle a i)
/-- Characterization of `IsEF1` in terms of player bundles. -/
theorem isEF1_iff [Fintype α] [LE R] {u : ι → Finset α → R} {a : α → ι} : IsEF1 u a ↔
    ∀ i j, u i (bundle a j) ≤ u i (bundle a i) ∨
      ∃ g ∈ bundle a j, u i ((bundle a j).erase g) ≤ u i (bundle a i) := .rfl
/-- An allocation that gives every player at most one good is envy-free up to one good, if
every player values every bundle at least as much as the empty one. -/
theorem isEF1_of_injective [Fintype α] [LE R] {u : ι → Finset α → R} {a : α → ι}
    (hu : ∀ i B, u i ∅ ≤ u i B) (ha : Function.Injective a) : IsEF1 u a := fun i j => by
  rcases (bundle a j).eq_empty_or_nonempty with h | ⟨g, hg⟩
  · rw [h]; exact Or.inl (hu i _)
  · have hs : (bundle a j).erase g = ∅ := Finset.eq_empty_of_forall_notMem fun g' hg' =>
      (Finset.mem_erase.1 hg').1 (ha ((mem_bundle.1 (Finset.mem_of_mem_erase hg')).trans
        (mem_bundle.1 hg).symm))
    exact Or.inr ⟨g, hg, by rw [hs]; exact hu i _⟩
end
end TauCeti.FairDivision
