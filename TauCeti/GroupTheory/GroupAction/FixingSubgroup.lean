/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.GroupAction.Embedding
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.Algebra.Group.Subgroup.Actions

/-!
# Pointwise fixing subgroups and fixed points

This file records small generic additions to Mathlib's `fixingSubgroup` API, together with their
additive `fixingAddSubgroup` counterparts: for a faithful action the subgroup fixing the whole
space pointwise is trivial, and dually a nontrivial subgroup has a fixed-point set different from
the whole space. The stabilizer of a pair under the diagonal action is the subgroup fixing both of
its coordinates, and more generally the stabilizer of a tuple of distinct points is the subgroup
fixing its range. The subgroup of a subgroup `H` fixing a set pointwise is the pullback of the
subgroup of `G` fixing it.
-/

public section

namespace TauCeti

/-- For a faithful action, the subgroup fixing the whole space pointwise is trivial. -/
@[to_additive (attr := simp)
  /-- For a faithful additive action, the additive subgroup fixing the whole space pointwise is
  trivial. -/]
theorem fixingSubgroup_univ {G α : Type*} [Group G] [MulAction G α] [FaithfulSMul G α] :
    fixingSubgroup G (Set.univ : Set α) = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun _ hg ↦ eq_of_smul_eq_smul fun x ↦ by
    rw [(mem_fixingSubgroup_iff G).1 hg x (Set.mem_univ x), one_smul]

/-- For a faithful action, a nontrivial subgroup moves some point: its fixed-point set is not the
whole space. -/
@[to_additive AddAction.fixedPoints_ne_univ_of_ne_bot
  /-- For a faithful additive action, a nontrivial additive subgroup moves some point: its
  fixed-point set is not the whole space. -/]
theorem MulAction.fixedPoints_ne_univ_of_ne_bot {G α : Type*} [Group G] [MulAction G α]
    [FaithfulSMul G α] {N : Subgroup G} (hN : N ≠ ⊥) : MulAction.fixedPoints N α ≠ Set.univ :=
  fun h ↦ hN <| eq_bot_iff.2 fun n hn ↦ fixingSubgroup_univ (G := G) (α := α) ▸
    (mem_fixingSubgroup_iff G).2 fun x _ ↦ (Subgroup.smul_def ⟨n, hn⟩ x).symm.trans
      (MulAction.mem_fixedPoints.1 (Set.eq_univ_iff_forall.1 h x) ⟨n, hn⟩)

/-- The stabilizer of a pair `(a, b)` under the diagonal action is the subgroup fixing `a` and
`b`. -/
@[to_additive AddAction.stabilizer_prod_eq_fixingAddSubgroup
  /-- The stabilizer of a pair `(a, b)` under the diagonal additive action is the additive
  subgroup fixing `a` and `b`. -/]
theorem MulAction.stabilizer_prod_eq_fixingSubgroup {G α : Type*} [Group G] [MulAction G α]
    (a b : α) : MulAction.stabilizer G (a, b) = fixingSubgroup G {a, b} := by
  ext g
  simp [mem_fixingSubgroup_iff]

/-- For a subgroup `H` of `G`, the elements of `H` fixing `s` pointwise are the elements of `H`
that lie in `fixingSubgroup G s`. -/
@[to_additive (attr := simp)
  /-- For an additive subgroup `H` of `G`, the elements of `H` fixing `s` pointwise are the
  elements of `H` that lie in `fixingAddSubgroup G s`. -/]
theorem fixingSubgroup_subgroupOf {G α : Type*} [Group G] [MulAction G α] (H : Subgroup G)
    (s : Set α) : (fixingSubgroup G s).subgroupOf H = fixingSubgroup H s := by
  simp [Subgroup.ext_iff, Subgroup.mem_subgroupOf, mem_fixingSubgroup_iff, Subgroup.smul_def]

end TauCeti

namespace MulAction

/-- An element fixes a tuple of distinct points exactly when it fixes each of its points. -/
@[to_additive /-- An element fixes a tuple of distinct points exactly when it fixes each of its
points. -/]
theorem stabilizer_embedding_eq_fixingSubgroup_range {G α ι : Type*} [Group G] [MulAction G α]
    (x : ι ↪ α) : stabilizer G x = fixingSubgroup G (Set.range x) := by
  ext g
  simp [mem_fixingSubgroup_iff, DFunLike.ext_iff, smul_apply]

end MulAction
