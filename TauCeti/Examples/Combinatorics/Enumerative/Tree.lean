/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Tree
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Examples for the classes of unlabelled trees

The numbers of rooted, free, edge-rooted and arc-rooted trees of sizes `1` and `2`. On one vertex
there is one tree and it has no edge. On two vertices there is one object in each class: in
particular the two orientations of the edge give the same arc-rooted tree, because an automorphism
of the tree exchanges them.
-/

public section

open SimpleGraph

namespace TauCeti.CombinatorialClass

/-- The only tree on two vertices is the complete graph. -/
theorem isTree_fin_two_iff {G : SimpleGraph (Fin 2)} : G.IsTree ↔ G = ⊤ := by
  refine ⟨fun hG ↦ ?_, ?_⟩
  · have h : G.Adj 0 1 := by
      obtain ⟨w, hw⟩ := hG.connected.preconnected.exists_adj_of_nontrivial 0
      obtain rfl : w = 1 := by have := hw.ne; omega
      exact hw
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h, h.symm]
  · rintro rfl
    rw [← pathGraph_two_eq_top]
    exact isTree_pathGraph_add_one 1

/-! ### One vertex -/

example : rootedTrees.count 1 = 1 := by
  rw [count_rootedTrees, Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨Quot.mk _ ⟨(⊥, 0), .of_subsingleton⟩⟩⟩
  rintro ⟨p⟩ ⟨q⟩
  exact congrArg _ (Subsingleton.elim p q)

example : freeTrees.count 1 = 1 := by
  rw [count_freeTrees, Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨Quot.mk _ ⟨⊥, .of_subsingleton⟩⟩⟩
  rintro ⟨p⟩ ⟨q⟩
  exact congrArg _ (Subsingleton.elim p q)

example : edgeRootedTrees.count 1 = 0 := by
  have : IsEmpty (Quot (EdgeRootedTreeRel 1)) := by
    refine ⟨Quot.ind ?_⟩
    rintro ⟨⟨G, e⟩, -, he⟩
    simp [Subsingleton.elim G ⊥] at he
  rw [count_edgeRootedTrees, Nat.card_of_isEmpty]

example : arcRootedTrees.count 1 = 0 := by
  have : IsEmpty (Quot (ArcRootedTreeRel 1)) :=
    ⟨Quot.ind fun p ↦ p.property.2.ne (Subsingleton.elim _ _)⟩
  rw [count_arcRootedTrees, Nat.card_of_isEmpty]

/-! ### Two vertices -/

example : rootedTrees.count 2 = 1 := by
  rw [count_rootedTrees, Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨Quot.mk _ ⟨(⊤, 0), isTree_fin_two_iff.2 rfl⟩⟩⟩
  rintro ⟨⟨G, v⟩, hG⟩ ⟨⟨H, w⟩, hH⟩
  obtain rfl := isTree_fin_two_iff.1 hG
  obtain rfl := isTree_fin_two_iff.1 hH
  exact Quot.sound (rootedTreeRel_iff.2 ⟨Iso.completeGraph (Equiv.swap v w), by simp⟩)

example : freeTrees.count 2 = 1 := by
  rw [count_freeTrees, Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨Quot.mk _ ⟨⊤, isTree_fin_two_iff.2 rfl⟩⟩⟩
  rintro ⟨G, hG⟩ ⟨H, hH⟩
  obtain rfl := isTree_fin_two_iff.1 hG
  obtain rfl := isTree_fin_two_iff.1 hH
  rfl

/-- The two orientations of the edge of the tree on two vertices are identified. -/
example : arcRootedTrees.count 2 = 1 := by
  rw [count_arcRootedTrees, Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨Quot.mk _ ⟨(⊤, (0, 1)), isTree_fin_two_iff.2 rfl, by simp⟩⟩⟩
  rintro ⟨⟨G, a, b⟩, hG, hab⟩ ⟨⟨H, c, d⟩, hH, hcd⟩
  obtain rfl := isTree_fin_two_iff.1 hG
  obtain rfl := isTree_fin_two_iff.1 hH
  refine Quot.sound (arcRootedTreeRel_iff.2 ⟨Iso.completeGraph (Equiv.swap a c), by simp, ?_⟩)
  have h : Equiv.swap a c b ≠ c := fun h ↦ hab.ne' (by simpa using congrArg (Equiv.swap a c) h)
  have : c ≠ d := hcd.ne
  suffices Equiv.swap a c b = d by simpa using this
  omega

example : edgeRootedTrees.count 2 = 1 := by
  rw [count_edgeRootedTrees, Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨Quot.mk _ ⟨(⊤, s(0, 1)), isTree_fin_two_iff.2 rfl, by simp⟩⟩⟩
  rintro ⟨⟨G, e⟩, hG, he⟩ ⟨⟨H, f⟩, hH, hf⟩
  obtain rfl := isTree_fin_two_iff.1 hG
  obtain rfl := isTree_fin_two_iff.1 hH
  have key : ∀ e : Sym2 (Fin 2), ¬e.IsDiag → e = s(0, 1) := by decide
  obtain rfl := key e (by simpa using he)
  obtain rfl := key f (by simpa using hf)
  rfl

end TauCeti.CombinatorialClass
