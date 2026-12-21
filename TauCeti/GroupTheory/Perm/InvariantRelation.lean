/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Finite

/-!
# Anchor profiles and common-neighbor counts for invariant binary relations

Let a map or permutation on `α` preserve a binary valuation or relation `r` in the sense that
`∀ x y, r (g x) (g y) = r x y`, and suppose `g` fixes every anchor in a list `l : List α`. Two
finite invariants of a point `x : α` are then preserved by `g`:

* `TauCeti.relationProfile r l x`, the list of pairs `(decide (x = z), r z x)` for `z ∈ l`,
  preserved by any injective map preserving `r` and fixing the anchors in `l`
  (`TauCeti.relationProfile_apply`). Recording `decide (x = z)` alongside `r z x` separates fixed
  anchors from other points with the same values of `r`.
* `TauCeti.commonNeighborCount r l x`, on a finite type `α` and for `Bool`-valued `r`, the number of
  points `y` with `r x y = true` and `r z y = true` for every `z ∈ l`, preserved by any permutation
  preserving `r` and fixing the anchors in `l` (`TauCeti.commonNeighborCount_apply`). Using a
  `Bool`-valued relation avoids `DecidableRel` dictionary overhead during kernel evaluation.

On a finite type, the hypothesis that a permutation preserves a relation need only be checked in
one direction: a permutation that maps a relation into itself preserves it
(`Equiv.Perm.rel_apply_iff_of_imp`).

## Main declarations

* `Equiv.Perm.rel_apply_iff_of_imp`: a permutation of a finite type that maps a relation into
  itself preserves it.
* `TauCeti.relationProfile`, `TauCeti.relationProfile_apply`: anchor profiles of a binary valuation
  and their invariance under relation-preserving injective maps fixing the anchors.
* `TauCeti.commonNeighborCount`, `TauCeti.commonNeighborCount_apply`: common-neighbor counts for a
  `Bool`-valued binary relation on a finite type and their invariance under permutations.
-/

public section

namespace TauCeti

/-- A permutation `g` of a finite type that maps a relation `R` into itself preserves it: `g x`
and `g y` are related exactly when `x` and `y` are. -/
theorem _root_.Equiv.Perm.rel_apply_iff_of_imp {α : Type*} [Finite α] {R : α → α → Prop}
    (g : Equiv.Perm α) (h : ∀ x y, R x y → R (g x) (g y)) (x y : α) :
    R (g x) (g y) ↔ R x y := by
  refine ⟨fun hxy ↦ ?_, h x y⟩
  -- the permutation of the pairs induced by `g` maps the finite set of related pairs into itself
  simpa using Equiv.Perm.perm_symm_on_of_perm_on_finite (f := g.prodCongr g)
    (p := fun q : α × α ↦ R q.1 q.2) (fun q ↦ h q.1 q.2) (x := (g x, g y)) hxy

/-- The profile of `x` relative to a binary valuation `r` and an ordered list `l` of anchor
points: for each `z ∈ l`, whether `x = z` together with `r z x`. Recording equality alongside
`r z x` distinguishes fixed anchors from other points sharing the same relation pattern. The body
is exposed so that `decide` can evaluate profiles in importing modules. -/
@[expose] def relationProfile {α β : Type*} [DecidableEq α] (r : α → α → β) (l : List α)
    (x : α) : List (Bool × β) :=
  l.map fun z ↦ (decide (x = z), r z x)

/-- Unfolding `relationProfile` as a map over the list of anchors. -/
theorem relationProfile_def {α β : Type*} [DecidableEq α] (r : α → α → β) (l : List α) (x : α) :
    relationProfile r l x = l.map fun z ↦ (decide (x = z), r z x) := (rfl)

/-- The profile relative to the empty anchor list is empty. -/
@[simp]
theorem relationProfile_nil {α β : Type*} [DecidableEq α] (r : α → α → β) (x : α) :
    relationProfile r [] x = [] := (rfl)

/-- Extending the anchor list by `z` prepends `(decide (x = z), r z x)` to the profile. -/
@[simp]
theorem relationProfile_cons {α β : Type*} [DecidableEq α] (r : α → α → β) (z : α) (l : List α)
    (x : α) :
    relationProfile r (z :: l) x = (decide (x = z), r z x) :: relationProfile r l x := (rfl)

/-- An injective map preserving `r` and fixing every anchor in `l` preserves
`relationProfile r l`. -/
theorem relationProfile_apply {α β : Type*} [DecidableEq α] {r : α → α → β} {g : α → α}
    (hginj : Function.Injective g) (hg : ∀ x y, r (g x) (g y) = r x y) {l : List α}
    (hl : ∀ z ∈ l, g z = z) (x : α) :
    relationProfile r l (g x) = relationProfile r l x := by
  apply List.map_congr_left
  intro z hz
  have hfix := hl z hz
  exact Prod.ext (Bool.decide_congr ⟨fun h ↦ hginj (h.trans hfix.symm), fun h ↦ h ▸ hfix⟩)
    (by simpa only [hfix] using hg z x)

/-- The number of points `y` of a finite type `α` satisfying `r x y = true` together with
`r z y = true` for every anchor `z ∈ l`. In a directed or undirected graph encoded by `r`, this is
the number of common out-neighbors of `x` and the anchors in `l`. The body is exposed so that
`decide` can evaluate counts in importing modules. -/
@[expose] def commonNeighborCount {α : Type*} [Fintype α] (r : α → α → Bool) (l : List α)
    (x : α) : ℕ :=
  (Finset.univ.filter fun y ↦ r x y = true ∧ ∀ z ∈ l, r z y = true).card

/-- Unfolding `commonNeighborCount` as the cardinality of the filtered universe. -/
theorem commonNeighborCount_def {α : Type*} [Fintype α] (r : α → α → Bool) (l : List α) (x : α) :
    commonNeighborCount r l x =
      (Finset.univ.filter fun y ↦ r x y = true ∧ ∀ z ∈ l, r z y = true).card := (rfl)

/-- With no anchors, `commonNeighborCount` counts the points `y` with `r x y = true`. -/
@[simp]
theorem commonNeighborCount_nil {α : Type*} [Fintype α] (r : α → α → Bool) (x : α) :
    commonNeighborCount r [] x = (Finset.univ.filter fun y ↦ r x y = true).card := by
  simp [commonNeighborCount]

/-- Transport the anchors with the permutation. No anchor needs to be fixed, and their
order and multiplicities in the new list are irrelevant. -/
theorem commonNeighborCount_apply_of_mem_iff {α : Type*} [Fintype α] {r : α → α → Bool}
    {g : Equiv.Perm α} (hg : ∀ x y, r (g x) (g y) = r x y) {l l' : List α}
    (hl : ∀ z, g z ∈ l' ↔ z ∈ l) (x : α) :
    commonNeighborCount r l' (g x) = commonNeighborCount r l x := by
  symm
  apply Finset.card_equiv g
  intro y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hg]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h z hz
    obtain ⟨w, rfl⟩ := g.surjective z
    rw [hg]
    exact h w ((hl w).mp hz)
  · intro h z hz
    rw [← hg]
    exact h _ ((hl z).mpr hz)

/-- A permutation preserving `r` and fixing every anchor in `l` preserves
`commonNeighborCount r l`. -/
theorem commonNeighborCount_apply {α : Type*} [Fintype α] {r : α → α → Bool} {g : Equiv.Perm α}
    (hg : ∀ x y, r (g x) (g y) = r x y) {l : List α} (hl : ∀ z ∈ l, g z = z) (x : α) :
    commonNeighborCount r l (g x) = commonNeighborCount r l x := by
  refine commonNeighborCount_apply_of_mem_iff hg (fun z ↦ ?_) x
  constructor
  · intro hz
    rwa [g.injective (hl _ hz)] at hz
  · intro hz
    rwa [hl _ hz]

end TauCeti
