/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Set.Card

/-!
# The elements of a subgroup outside a smaller one

For subgroups `H ≤ K` the set `K \ H` has `Nat.card K - Nat.card H` elements, also when the
subgroups are infinite and the cardinalities have the value `0`: if `H` is infinite and `K \ H` is
not empty, it contains a coset of `H` and is infinite too. The trivial subgroup has no elements
other than `1`.

## Main results

* `Subgroup.ncard_coe_sdiff_coe`, `AddSubgroup.ncard_coe_sdiff_coe`: the count of `K \ H`.
* `Subgroup.isEmpty_subtype_mem_bot_and_ne_one`,
  `AddSubgroup.isEmpty_subtype_mem_bot_and_ne_zero`: the trivial subgroup has no nontrivial
  elements.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- For subgroups `H ≤ K`, there are `Nat.card K - Nat.card H` elements of `K` outside `H`. This
holds without a finiteness hypothesis, with the convention that infinite cardinalities are `0`. -/
@[to_additive /-- For additive subgroups `H ≤ K`, there are `Nat.card K - Nat.card H` elements of
`K` outside `H`. This holds without a finiteness hypothesis, with the convention that infinite
cardinalities are `0`. -/]
theorem ncard_coe_sdiff_coe {H K : Subgroup G} (h : H ≤ K) :
    ((K : Set G) \ H).ncard = Nat.card K - Nat.card H := by
  rcases (H : Set G).finite_or_infinite with hH | hH
  · exact Set.ncard_sdiff (SetLike.coe_subset_coe.2 h) hH
  · have hK : Nat.card K = 0 := (hH.mono (SetLike.coe_subset_coe.2 h)).ncard
    rw [hK, Nat.zero_sub]
    rcases ((K : Set G) \ H).eq_empty_or_nonempty with he | ⟨x, hxK, hxH⟩
    · simp [he]
    · -- the coset `x H` is contained in `K \ H`
      refine ((hH.image (mul_right_injective x).injOn).mono ?_).ncard
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨K.mul_mem hxK (h hy), fun hxy ↦ hxH ((H.mul_mem_cancel_right hy).1 hxy)⟩

/-- The trivial subgroup has no nontrivial elements. -/
@[to_additive /-- The trivial additive subgroup has no nonzero elements. -/]
instance isEmpty_subtype_mem_bot_and_ne_one :
    IsEmpty {g : G // g ∈ (⊥ : Subgroup G) ∧ g ≠ 1} :=
  ⟨fun g ↦ g.property.2 (mem_bot.1 g.property.1)⟩

end Subgroup
