/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Finset.Filter
public import Mathlib.Order.Monotone.Basic

/-!
# Fair division of indivisible goods

An allocation `a : α → ι` assigns each good to one player. To compare bundles, player `i`
uses the same valuation `u i` for both bundles. Envy-freeness up to one good (EF1) permits
removing a single good from the envied bundle. Empty bundles need no removal when valuations
are monotone, as made precise by `isEF1_iff_of_monotone`.

## References

* I. Caragiannis et al., *The Unreasonable Fairness of Maximum Nash Welfare*,
  Definitions 2.2 and 2.4.
-/

public section

namespace TauCeti.FairDivision

variable {ι α R : Type*} [Fintype α] [DecidableEq ι] {a : α → ι} {i j : ι} {g : α}

/-- The goods assigned to player `i` by allocation `a`. -/
def bundle (a : α → ι) (i : ι) : Finset α :=
  Finset.univ.filter fun g ↦ a g = i

@[simp] theorem mem_bundle : g ∈ bundle a i ↔ a g = i := by
  simp [bundle]

/-- A good cannot belong to the bundles of two distinct players. -/
theorem disjoint_bundle (a : α → ι) (h : i ≠ j) : Disjoint (bundle a i) (bundle a j) := by
  exact Finset.disjoint_left.mpr fun _ hi hj ↦ h ((mem_bundle.mp hi).symm.trans (mem_bundle.mp hj))

variable {u : ι → Finset α → R}

/-- Pareto optimality excludes any reassignment that makes a player strictly better off
while all players weakly gain. -/
def IsParetoOptimal [LE R] (u : ι → Finset α → R) (a : α → ι) : Prop :=
  ∀ b : α → ι, (∀ i, u i (bundle a i) ≤ u i (bundle b i)) →
    ∀ i, u i (bundle b i) ≤ u i (bundle a i)

theorem isParetoOptimal_iff [LE R] :
    IsParetoOptimal u a ↔ ∀ b : α → ι, (∀ i, u i (bundle a i) ≤ u i (bundle b i)) →
      ∀ i, u i (bundle b i) ≤ u i (bundle a i) := Iff.rfl

/-- Any weak improvement on a Pareto optimal allocation preserves every player's value. -/
theorem IsParetoOptimal.eq_of_le [PartialOrder R] (h : IsParetoOptimal u a) {b : α → ι}
    (hb : ∀ i, u i (bundle a i) ≤ u i (bundle b i)) (i : ι) :
    u i (bundle b i) = u i (bundle a i) :=
  le_antisymm (isParetoOptimal_iff.mp h b hb i) (hb i)

variable [DecidableEq α]

/-- Player `i` either does not envy `j`, or ceases to envy `j` after one good is removed
from the bundle of `j`. This condition is required for every ordered pair of players. -/
def IsEF1 [LE R] (u : ι → Finset α → R) (a : α → ι) : Prop :=
  ∀ i j, u i (bundle a j) ≤ u i (bundle a i) ∨
    ∃ g ∈ bundle a j, u i ((bundle a j).erase g) ≤ u i (bundle a i)

theorem isEF1_iff [LE R] :
    IsEF1 u a ↔ ∀ i j, u i (bundle a j) ≤ u i (bundle a i) ∨
      ∃ g ∈ bundle a j, u i ((bundle a j).erase g) ≤ u i (bundle a i) := Iff.rfl

/-- For monotone valuations it suffices, and is necessary, to exhibit a removable good
for each comparison against a nonempty bundle. -/
theorem isEF1_iff_of_monotone [Preorder R] (hu : ∀ i, Monotone (u i)) :
    IsEF1 u a ↔ ∀ i j, (bundle a j).Nonempty →
      ∃ g ∈ bundle a j, u i ((bundle a j).erase g) ≤ u i (bundle a i) := by
  rw [isEF1_iff]
  constructor
  · rintro h i j ⟨g, hg⟩
    rcases h i j with hle | he
    · exact ⟨g, hg, (hu i (Finset.erase_subset _ _)).trans hle⟩
    · exact he
  · intro h i j
    rcases (bundle a j).eq_empty_or_nonempty with he | hn
    · left
      rw [he]
      exact hu i (Finset.empty_subset _)
    · exact Or.inr (h i j hn)

end TauCeti.FairDivision
