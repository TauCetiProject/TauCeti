/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.CompleteLattice.Finset

/-!
# Unions over disjoint sums and products of finite sets

These complement Mathlib's `Finset.set_biUnion_union` and `Finset.set_biUnion_insert`: a union
indexed by the disjoint sum `s.disjSum t` splits into the unions over `s` and over `t`, and the
intersection of the unions over `s` and over `t` is the union of the pairwise intersections,
indexed by the product `s ×ˢ t`. The latter is the form of Mathlib's `biSup_inf_biSup` for sets
indexed by finite sets.

## Main results

* `Finset.set_biInter_attach_image` reindexes an intersection over an image of `s.attach`.
* `Finset.set_biUnion_disjSum`: `⋃_{x ∈ s.disjSum t} f x` is the union of
  `⋃_{a ∈ s} f (inl a)` and `⋃_{b ∈ t} f (inr b)`.
* `Finset.set_biUnion_product_inter`:
  `⋃_{p ∈ s ×ˢ t} (f p.1 ∩ g p.2) = (⋃_{a ∈ s} f a) ∩ ⋃_{b ∈ t} g b`.
-/

public section

namespace Finset

variable {α β γ : Type*}

/-- The union over the disjoint sum `s.disjSum t` is the union of the unions over its two
summands. -/
theorem set_biUnion_disjSum (s : Finset α) (t : Finset β) (f : α ⊕ β → Set γ) :
    ⋃ x ∈ s.disjSum t, f x = (⋃ a ∈ s, f (.inl a)) ∪ ⋃ b ∈ t, f (.inr b) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_union, exists_prop, Sum.exists, inl_mem_disjSum,
    inr_mem_disjSum]

/-- The intersection of two finite unions is the union of the pairwise intersections, indexed by
the product of the two index sets. -/
theorem set_biUnion_product_inter (s : Finset α) (t : Finset β) (f : α → Set γ)
    (g : β → Set γ) :
    ⋃ p ∈ s ×ˢ t, f p.1 ∩ g p.2 = (⋃ a ∈ s, f a) ∩ ⋃ b ∈ t, g b := by
  simpa [coe_product] using (biSup_inf_biSup (f := f) (g := g) (s := (s : Set α))
    (t := (t : Set β))).symm

/-- An intersection indexed by the image of an attached finset can be indexed directly
by its elements and their membership proofs. -/
theorem set_biInter_attach_image [DecidableEq β] (s : Finset α)
    (f : s → β) (g : β → Set γ) :
    ⋂ b ∈ s.attach.image f, g b = ⋂ a, ⋂ ha : a ∈ s, g (f ⟨a, ha⟩) := by
  rw [Finset.set_biInter_finset_image]
  simp only [Finset.mem_attach, Set.iInter_true, Set.iInter_subtype]

end Finset
