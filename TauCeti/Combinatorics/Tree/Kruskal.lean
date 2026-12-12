/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.HomeomorphicEmbedding
public import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.WellFoundedSet

/-!
# Kruskal's tree theorem

`TauCeti.PlaneTree.wellQuasiOrdered_embeds_iff` characterizes the well-quasi-orders on labels
by homeomorphic embedding of finite labelled plane trees. In particular, over a finite alphabet
with labels compared by equality, every infinite sequence of trees contains an earlier tree
that embeds into a later one.

The Nash-Williams proof uses Mathlib's minimal bad sequences and Higman's lemma. The children
of the trees in a minimal bad sequence form a partially well-ordered set, so Higman's lemma
compares two lists of children along a subsequence with increasing root labels.

## References

* J. Gallier, *What's so special about Kruskal's theorem and the ordinal Γ₀? A survey of some
  results in proof theory*, Ann. Pure Appl. Logic 53 (1991), Theorem 4.5.
* C. St. J. A. Nash-Williams, *On well-quasi-ordering finite trees*, Proc. Cambridge Philos.
  Soc. 59 (1963), 833–835.
-/

public section

namespace TauCeti.PlaneTree

open Set PartiallyWellOrderedOn

variable {α : Type*} {r : α → α → Prop}

private theorem partiallyWellOrderedOn_children_of_minBadSeq {t : ℕ → PlaneTree α}
    (ht : IsBadSeq (Embeds r) univ t) (hmin : ∀ n, IsMinBadSeq (Embeds r) size univ n t) :
    {s | ∃ n, s ∈ (t n).children}.PartiallyWellOrderedOn (Embeds r) := by
  rw [iff_forall_not_isBadSeq]
  rintro u ⟨hu, hbad⟩
  choose p hp using hu
  -- Start the replacement tail at a child with the least parent index.
  let k := Function.argmin p
  let cut := p k
  let v (i : ℕ) := if i < cut then t i else u (k + (i - cut))
  have hsize : (u k).size < (t cut).size := by
    simpa only [cut, node_label_children] using
      (size_lt_size_of_mem (a := (t cut).label) (hp k))
  apply hmin cut v (fun i hi ↦ by simp [v, hi]) (by simpa [v] using hsize)
  refine ⟨fun _ ↦ mem_univ _, fun i j hij he ↦ ?_⟩
  by_cases hj : j < cut
  · exact ht.2 i j hij (by simpa [v, hj, hij.trans hj] using he)
  -- An embedding from the prefix into the new tail would also reach a later parent.
  by_cases hi : i < cut
  · have hparent := hi.trans_le (Function.argmin_le p (k + (j - cut)))
    exact ht.2 _ _ hparent (.of_mem_children (hp _) (by simpa [v, hi, hj] using he))
  · exact hbad (k + (i - cut)) (k + (j - cut)) (by omega)
      (by simpa [v, hi, hj] using he)

/-- Kruskal's tree theorem. Homeomorphic embedding of finite labelled plane trees is a
well-quasi-order exactly when the preorder on labels is a well-quasi-order. -/
@[simp] theorem wellQuasiOrdered_embeds_iff (r : α → α → Prop) [IsPreorder α r] :
    WellQuasiOrdered (Embeds r) ↔ WellQuasiOrdered r := by
  constructor
  · intro h f
    obtain ⟨i, j, hij, he⟩ := h (fun n ↦ node (f n) [])
    exact ⟨i, j, hij, by simpa [embeds_node_nil_iff, labels_node] using he⟩
  · intro hr
    rw [← partiallyWellOrderedOn_univ_iff, iff_not_exists_isMinBadSeq size]
    rintro ⟨t, ht, hmin⟩
    have hc := partiallyWellOrderedOn_children_of_minBadSeq ht hmin
    have hl := hc.partiallyWellOrderedOn_sublistForall₂ (Embeds r)
    obtain ⟨g, hg⟩ := hr.exists_monotone_subseq fun n ↦ (t n).label
    obtain ⟨i, j, hij, hchildren⟩ := hl.exists_lt (f := fun n ↦ (t (g n)).children)
      (fun n s hs ↦ ⟨g n, hs⟩)
    apply ht.2 _ _ (g.strictMono hij)
    simpa only [node_label_children] using Embeds.node (hg i j hij.le) hchildren

end TauCeti.PlaneTree
