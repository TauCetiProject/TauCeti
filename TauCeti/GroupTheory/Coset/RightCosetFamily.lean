/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Basic

/-!
# Families of right cosets naming the same cosets

Let `H` be a subgroup of a group `G`. A family `a : ι → G` names the right cosets `H aᵢ`, written
`op (a i) • H` in Mathlib. If two families `a : ι → G` and `b : ι' → G` each name pairwise distinct
right cosets, and the unions of their cosets agree, then they name the same cosets, so they are
matched by a bijection `e : ι ≃ ι'` with `H b_{e i} = H aᵢ`.

This is the bookkeeping behind the independence of a Hecke operator from the representatives
chosen: a Hecke operator is a sum over representatives `aᵢ` of the right cosets into which a double
coset `H g H` decomposes, and when each summand depends only on the coset `H aᵢ`, two decompositions
give the same sum.

## Main results

* `Subgroup.exists_equiv_rightCoset_eq_of_iUnion_eq`: two families of pairwise distinct right cosets
  with the same union are matched by a bijection of their index types.
-/

public section

open MulOpposite

open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G] {H : Subgroup G}

/-- **Two families of right cosets with the same union are matched by a bijection.** If the right
cosets `H aᵢ` are pairwise distinct, the right cosets `H bⱼ` are pairwise distinct, and
`⋃ᵢ H aᵢ = ⋃ⱼ H bⱼ`, then there is a bijection `e : ι ≃ ι'` with `H b_{e i} = H aᵢ`. -/
theorem exists_equiv_rightCoset_eq_of_iUnion_eq {ι ι' : Type*} {a : ι → G} {b : ι' → G}
    (h : ⋃ i, op (a i) • (H : Set G) = ⋃ j, op (b j) • (H : Set G))
    (ha : Function.Injective fun i ↦ op (a i) • (H : Set G))
    (hb : Function.Injective fun j ↦ op (b j) • (H : Set G)) :
    ∃ e : ι ≃ ι', ∀ i, op (b (e i)) • (H : Set G) = op (a i) • (H : Set G) := by
  -- A member `x` of a right coset `H y` has `H x = H y`.
  have hcoset {x y : G} (hx : x ∈ op y • (H : Set G)) : op y • (H : Set G) = op x • (H : Set G) :=
    (rightCoset_eq_iff H).mpr ((mem_rightCoset_iff y).mp hx)
  have hself (x : G) : x ∈ op x • (H : Set G) := mem_own_rightCoset H.toSubmonoid x
  -- Each coset of one family is a coset of the other; injectivity makes the two choices inverse.
  choose f hf using fun i ↦ Set.mem_iUnion.mp (h ▸ Set.mem_iUnion_of_mem i (hself (a i)))
  choose g hg using fun j ↦ Set.mem_iUnion.mp (h.symm ▸ Set.mem_iUnion_of_mem j (hself (b j)))
  refine ⟨⟨f, g, fun i ↦ ha ?_, fun j ↦ hb ?_⟩, fun i ↦ hcoset (hf i)⟩
  · exact (hcoset (hg (f i))).trans (hcoset (hf i))
  · exact (hcoset (hf (g j))).trans (hcoset (hg j))

end Subgroup
