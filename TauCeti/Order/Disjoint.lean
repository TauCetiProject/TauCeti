/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.SupIndep

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pairwise disjoint families

`Pairwise.disjoint_iff_ne` characterizes disjointness in a pairwise disjoint family by inequality
of the indices, as soon as one of the two elements is different from bottom. It reduces
disjointness questions for such a family to questions about its labels.

`Pairwise.disjoint_fin_cons` prepends to a pairwise disjoint family an element disjoint from all
its members, and `Pairwise.disjoint_uncurry` combines pairwise disjoint families below the
members of a pairwise disjoint family into one family indexed by pairs. Together they build
partitions by subdividing the cells of a coarser partition. `Pairwise.exists_preimage_singleton_eq`
labels the points of a pairwise disjoint cover of a type by the index of their member.

`Finset.SupIndep.map_finset_sup` and `Set.PairwiseDisjoint.map_finset_sup` show that any map
sending `⊥` to `0` and disjoint binary suprema to sums sends supremum-independent (and in a
distributive lattice, pairwise-disjoint) finite suprema to sums.

`Disjoint.eq_sup_iff` says that, in a generalized Boolean algebra, `a = b ⊔ c` for `c` disjoint
from `b` exactly when `b ≤ a` and `a \ b = c`.
-/

public section

namespace Pairwise

/-- In a pairwise disjoint family, an element different from bottom is disjoint from another
member of the family exactly when their indices differ. -/
theorem disjoint_iff_ne {α : Type*} [PartialOrder α] [OrderBot α] {ι : Type*} {f : ι → α}
    (h : Pairwise (Function.onFun Disjoint f)) {i j : ι} (hi : f i ≠ ⊥) :
    Disjoint (f i) (f j) ↔ i ≠ j :=
  ⟨fun hd hij ↦ hd.ne hi (congrArg f hij), fun hij ↦ h hij⟩

/-- Prepending an element disjoint from every member of a pairwise disjoint family keeps the
family pairwise disjoint. -/
theorem disjoint_fin_cons {α : Type*} [PartialOrder α] [OrderBot α] {n : ℕ} {b : α}
    {f : Fin n → α} (h : Pairwise (Function.onFun Disjoint f)) (hb : ∀ j, Disjoint b (f j)) :
    Pairwise (Function.onFun Disjoint (Fin.cons b f : Fin (n + 1) → α)) :=
  pairwise_fin_succ_iff.2 ⟨fun i ↦ by simpa [Function.onFun] using (hb i).symm,
    fun j ↦ by simpa [Function.onFun] using hb j, by simpa [Function.onFun] using h⟩

/-- Pairwise disjoint families `f i`, each lying below the member `g i` of a pairwise disjoint
family `g`, combine into a pairwise disjoint family indexed by pairs. -/
theorem disjoint_uncurry {α κ ι : Type*} [PartialOrder α] [OrderBot α] {g : κ → α}
    {f : κ → ι → α} (hg : Pairwise (Function.onFun Disjoint g))
    (hf : ∀ i, Pairwise (Function.onFun Disjoint (f i))) (hfg : ∀ i j, f i j ≤ g i) :
    Pairwise (Function.onFun Disjoint (Function.uncurry f)) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ hne
  rcases eq_or_ne i i' with rfl | hii'
  · exact hf i fun hjj' ↦ hne (Prod.ext rfl hjj')
  · exact (hg hii').mono (hfg i j) (hfg i' j')

/-- A pairwise disjoint family of sets covering the whole type is the family of fibres of a map
to its index type: each point is sent to the index of the member containing it. -/
theorem exists_preimage_singleton_eq {α ι : Type*} {s : ι → Set α}
    (h : Pairwise (Function.onFun Disjoint s)) (hcover : ⋃ i, s i = Set.univ) :
    ∃ f : α → ι, ∀ i, f ⁻¹' {i} = s i := by
  choose f hf using fun x ↦ Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ x)
  refine ⟨f, fun i ↦ Set.ext fun x ↦ ⟨fun hx ↦ Set.mem_singleton_iff.mp hx ▸ hf x,
    fun hx ↦ by_contra fun hne ↦ Set.disjoint_left.mp (h hne) (hf x) hx⟩⟩

end Pairwise

/-- A map out of a bounded lattice that sends `⊥` to `0` and disjoint binary suprema to addition
sends every supremum-independent finite supremum to a sum. -/
theorem Finset.SupIndep.map_finset_sup {α ι M : Type*}
    [Lattice α] [OrderBot α] [AddCommMonoid M]
    {s : Finset ι} {U : ι → α} (hind : s.SupIndep U)
    (φ : α → M) (hbot : φ ⊥ = 0)
    (hsup : ∀ ⦃a b : α⦄, Disjoint a b → φ (a ⊔ b) = φ a + φ b) :
    φ (s.sup U) = ∑ i ∈ s, φ (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sum_empty, hbot]
  | insert a s ha ih =>
    have hda : Disjoint (U a) (s.sup U) :=
      hind (Finset.subset_insert a s) (Finset.mem_insert_self a s) ha
    rw [Finset.sup_insert, hsup hda, Finset.sum_insert ha,
      ih (hind.subset (Finset.subset_insert a s))]

/-- A map out of a bounded distributive lattice that sends `⊥` to `0` and disjoint binary suprema
to addition sends every pairwise-disjoint finite supremum to a sum. -/
theorem Set.PairwiseDisjoint.map_finset_sup {α ι M : Type*}
    [DistribLattice α] [OrderBot α] [AddCommMonoid M]
    {s : Finset ι} {U : ι → α} (hdisj : (s : Set ι).PairwiseDisjoint U)
    (φ : α → M) (hbot : φ ⊥ = 0)
    (hsup : ∀ ⦃a b : α⦄, Disjoint a b → φ (a ⊔ b) = φ a + φ b) :
    φ (s.sup U) = ∑ i ∈ s, φ (U i) :=
  hdisj.supIndep.map_finset_sup φ hbot hsup

/-- In a generalized Boolean algebra, `a` is the supremum of `b` and an element `c` disjoint from
`b` exactly when `b ≤ a` and `c = a \ b`. -/
theorem Disjoint.eq_sup_iff {α : Type*} [GeneralizedBooleanAlgebra α] {a b c : α}
    (hbc : Disjoint b c) : a = b ⊔ c ↔ b ≤ a ∧ a \ b = c :=
  ⟨by rintro rfl; exact ⟨le_sup_left, hbc.sup_sdiff_cancel_left⟩,
    by rintro ⟨h, rfl⟩; exact (_root_.sup_sdiff_cancel_right h).symm⟩
