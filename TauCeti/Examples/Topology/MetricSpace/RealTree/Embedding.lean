/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.AddressDist
public import TauCeti.Topology.MetricSpace.RealTree.Basic
import TauCeti.Topology.MetricSpace.RealTree.AddCircle
import TauCeti.Topology.MetricSpace.RealTree.Embedding
import TauCeti.Topology.MetricSpace.RealTree.FourPoint

/-!
# The tree of words as a real tree

The words over an alphabet `α` are the vertices of a tree, in which the parent of a nonempty word is
obtained by removing its last letter. For `α = ℕ` these words are the Ulam–Harris addresses, and the
vertices of a plane tree form a subtree. With edges of length `1`, this tree is a real tree, which
contains the words at their distances in the tree. It is the union of its edges, and it is not
compact when `α` is nonempty, since there are then words of every length.

The second example shows that a circle of nonzero length, with its arc-length metric, embeds
isometrically in no real tree.
-/

public section

open Metric Set

namespace TauCeti.Examples.RealTreeEmbedding

universe u

/-- **The tree of words with unit edges.** There is a real tree `T` that contains the words over `α`
at the distances `List.addressDist`, and is the union of the segments between a word and its parent,
where the empty word is its own parent. If `α` is nonempty, then `T` is not compact. -/
theorem exists_isRealTree_words (α : Type u) [DecidableEq α] :
    ∃ (T : Type u) (_ : MetricSpace T) (f : List α → T), IsRealTree T ∧
      (∀ u v, dist (f u) (f v) = u.addressDist v) ∧
      (∀ p, ∃ u, p ∈ treeSegment (f u.dropLast) (f u)) ∧ (Nonempty α → ¬ CompactSpace T) := by
  let _ : PseudoMetricSpace (List α) :=
    { dist u v := u.addressDist v
      dist_self := by simp
      dist_comm u v := by rw [List.addressDist_comm]
      dist_triangle u v w := mod_cast List.addressDist_triangle u v w }
  -- the defining formula of the distance just introduced
  have hword (u v : List α) : dist u v = u.addressDist v := rfl
  have h : FourPointCondition (List α) := ⟨fun u v w x ↦ by
    simp only [hword]
    exact_mod_cast List.addressDist_add_addressDist_le_max u v w x⟩
  obtain ⟨T, _, f, hT, hf, hspan⟩ := h.exists_isRealTree_isometry []
  have hdist (u v : List α) : dist (f u) (f v) = u.addressDist v := by
    rw [hf.dist_eq, hword]
  refine ⟨T, _, f, hT, hdist, fun p ↦ ?_, fun ⟨a⟩ hc ↦ ?_⟩
  · -- the segment from the root to a word is the union of the edges above its prefixes
    obtain ⟨u, hu⟩ := hspan p
    induction u using List.reverseRecOn with
    | nil => exact ⟨[], hu⟩
    | append_singleton u a ih =>
      have hmem : f u ∈ treeSegment (f []) (f (u ++ [a])) := by simp [hdist]
      rw [← hT.fourPointCondition.treeSegment_union_treeSegment hmem] at hu
      exact hu.elim ih fun hu ↦ ⟨u ++ [a], by rwa [List.dropLast_concat]⟩
  · -- the word made of `n` letters `a` is at distance `n` from the root
    obtain ⟨n, hn⟩ := exists_nat_gt (diam (univ : Set T))
    have hle := dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ (f []))
      (mem_univ (f (List.replicate n a)))
    rw [hdist, List.addressDist_nil_left, List.length_replicate] at hle
    exact hn.not_ge hle

/-- A circle of nonzero length does not embed isometrically in a real tree. -/
example {p : ℝ} (hp : p ≠ 0) {T : Type*} [MetricSpace T] (hT : IsRealTree T)
    (f : AddCircle p → T) : ¬ Isometry f :=
  fun hf ↦ AddCircle.not_fourPointCondition hp (hT.fourPointCondition.of_isometry hf)

end TauCeti.Examples.RealTreeEmbedding
