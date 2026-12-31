/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Pairwise.Lattice

/-!
# Sums along maps with pairwise disjoint nonempty sets

If `y : α → X` maps elements of a finite set `Q` to points whose associated sets `B (y x)` are
nonempty and separated whenever `x ≠ x'`, then `y` is injective on `Q` and its image is pairwise
disjoint for `B`. Consequently, any upper bound on sums over finite sets with pairwise disjoint
`B`-sets also bounds the sum along `y`.

## Main results

* `TauCeti.sum_le_of_pairwiseDisjoint_of_nonempty`: bounding `∑ x ∈ Q, w (y x)` by a uniform
  bound on sums over finite pairwise disjoint families.
-/

public section

namespace TauCeti

/-- If `y : α → X` maps points of `Q` to points whose sets `B (y x)` are nonempty and separated
whenever `x ≠ x'`, then `y` is injective on `Q` and its image is pairwise disjoint for `B`. Hence,
if `S` bounds `∑ p ∈ s, w p` for every finite `s` that is pairwise disjoint for `B`, then
`∑ x ∈ Q, w (y x) ≤ S`. -/
theorem sum_le_of_pairwiseDisjoint_of_nonempty {α X Y M : Type*} [AddCommMonoid M] [LE M]
    {B : X → Set Y} {Q : Finset α} {y : α → X}
    (hne : ∀ x ∈ Q, (B (y x)).Nonempty)
    (hsep : ∀ x ∈ Q, ∀ x' ∈ Q, ∀ z, z ∈ B (y x) → z ∈ B (y x') → x = x')
    (w : X → M) {S : M}
    (hS : ∀ s : Finset X, (s : Set X).PairwiseDisjoint B → ∑ p ∈ s, w p ≤ S) :
    ∑ x ∈ Q, w (y x) ≤ S := by
  classical
  have hinj : (Q : Set α).InjOn y := fun x hx x' hx' he ↦ by
    obtain ⟨z, hz⟩ := hne x hx
    exact hsep x hx x' hx' z hz (he ▸ hz)
  rw [← Finset.sum_image (f := w) hinj]
  refine hS _ ?_
  rw [Finset.coe_image, hinj.pairwiseDisjoint_image, Set.pairwiseDisjoint_iff]
  exact fun x hx x' hx' ⟨z, hz, hz'⟩ ↦ hsep x hx x' hx' z hz hz'

end TauCeti
