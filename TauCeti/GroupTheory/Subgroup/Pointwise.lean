/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.Coset.Basic

/-!
# Pointwise coset and closure lemmas for subgroups

This file records elementary pointwise-coset lemmas for subgroups and additive subgroups:
membership in a subgroup and in a left coset forces the coset representative into the subgroup
(`Subgroup.mem_of_mem_of_mem_smul`), and a generating set contained in a coset whose
representative lies in the subgroup forces the subgroup to be the whole group
(`Subgroup.eq_top_of_closure_eq_top_of_subset_smul_of_mem`).
-/

public section

open scoped Pointwise

namespace Subgroup

/-- If an element of a subgroup `N` lies in a left coset `g • N`, then `g ∈ N`. -/
@[to_additive /-- If an element of an additive subgroup `N` lies in a left coset `g +ᵥ N`, then
`g ∈ N`. -/]
theorem mem_of_mem_of_mem_smul {G : Type*} [Group G] {N : Subgroup G} {g x : G}
    (hx : x ∈ N) (hxg : x ∈ g • (N : Set G)) : g ∈ N := by
  have hgx : g⁻¹ * x ∈ N := (mem_leftCoset_iff g).mp hxg
  simpa using N.mul_mem hx (N.inv_mem hgx)

/-- If a set generating `G` lies in a left coset `g • N` with `g ∈ N`, then `N = ⊤`. -/
@[to_additive /-- If a set generating `G` lies in a left coset `g +ᵥ N` with `g ∈ N`, then
`N = ⊤`. -/]
theorem eq_top_of_closure_eq_top_of_subset_smul_of_mem {G : Type*} [Group G] {S : Set G}
    {N : Subgroup G} {g : G} (hgen : closure S = ⊤) (hsub : S ⊆ g • (N : Set G))
    (hg : g ∈ N) : N = ⊤ :=
  eq_top_iff.mpr (hgen ▸ (closure_le N).mpr (smul_coe_set hg ▸ hsub))

end Subgroup
