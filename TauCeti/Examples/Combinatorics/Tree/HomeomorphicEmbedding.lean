/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Bounds.Defs
public import TauCeti.Combinatorics.Tree.HomeomorphicEmbedding
import TauCeti.Combinatorics.Tree.Plane.Address
import TauCeti.Data.List.Forall2

/-!
# Examples of homeomorphic embedding of plane trees

With labels compared by equality, embeddings respect sibling order and branching. Even a
root-preserving injection that preserves ancestry can fail to respect branching. A root with two
leaves embeds after one of its edges is subdivided, but cannot embed into a three-node path.

For trees with one label, a bad sequence has no earlier tree embedding into a later one.
With the first index equal to zero and at most `i + k` nodes at index `i`, the maximum lengths
for `k = 1, 2, 3` are respectively `1, 2, 5`. The theorems
`isGreatest_badLengths_one`, `isGreatest_badLengths_two` and `isGreatest_badLengths_three`
give the upper bounds and prove that they are attained.
-/

public section

namespace TauCeti.Examples.HomeomorphicEmbedding

open PlaneTree

/-- A root labelled `a` with two leaves labelled `b` and `c` in that order. -/
private def cherry {α : Type*} (a b c : α) := node a [leaf b, leaf c]

/-- Swapping two differently labelled siblings gives incomparable trees. -/
example {α : Type*} {a b : α} (h : a ≠ b) :
    ¬ Embeds Eq (cherry a a b) (cherry a b a) ∧
    ¬ Embeds Eq (cherry a b a) (cherry a a b) := by
  have hne : cherry a a b ≠ cherry a b a := by simp [cherry, leaf_def, h]
  have hs : (cherry a a b).size = (cherry a b a).size := by simp [cherry]
  exact ⟨fun e ↦ hne (e.eq_of_size_le hs.ge), fun e ↦ hne.symm (e.eq_of_size_le hs.le)⟩

private def edge := node () [leaf ()]
private def pathThree := node () [edge]

private theorem not_embeds_cherry_pathThree : ¬ Embeds Eq (cherry () () ()) pathThree := by
  intro h
  simpa [cherry, pathThree] using h.eq_of_size_le (by simp [cherry, pathThree, edge])

/-- The two leaves can be sent to successive vertices of a path, preserving ancestry.
The cherry still does not embed into the path. -/
example :
    ¬ Embeds Eq (cherry () () ()) pathThree ∧
      ∃ φ : List ℕ → List ℕ, φ [] = [] ∧
        Set.InjOn φ {u | u ∈ (cherry () () ()).vertices} ∧
        (∀ u ∈ (cherry () () ()).vertices, φ u ∈ pathThree.vertices) ∧
        ∀ u ∈ (cherry () () ()).vertices, ∀ v ∈ (cherry () () ()).vertices,
          u <+: v → φ u <+: φ v := by
  refine ⟨not_embeds_cherry_pathThree, fun u ↦ if u = [2] then [1, 1] else u, ?_⟩
  simp [Set.InjOn, cherry, pathThree, edge, List.cons_prefix_cons]

private theorem embeds_cherry_node_cons_cons (u v : PlaneTree Unit) (ts : List (PlaneTree Unit)) :
    Embeds Eq (cherry () () ()) (node () (u :: v :: ts)) := by
  rw [cherry]
  exact .node rfl (.cons (leaf_embeds u) (.cons (leaf_embeds v) .nil))

/-- Subdividing the first edge of the cherry gives a larger tree into which it embeds. -/
example : Embeds Eq (cherry () () ()) (node () [edge, leaf ()]) :=
  embeds_cherry_node_cons_cons _ _ _

private theorem eq_leaf_or_edge_embeds (t : PlaneTree Unit) :
    t = leaf () ∨ Embeds Eq edge t := by
  rcases t with ⟨_, _ | ⟨u, us⟩⟩
  · exact Or.inl (leaf_def ()).symm
  · right
    rw [edge]
    exact .node rfl (.cons (leaf_embeds u) .nil)

-- Both leaves need distinct children at the image of the root.
private theorem embeds_cherry_node_singleton_iff {t : PlaneTree Unit} :
    Embeds Eq (cherry () () ()) (node () [t]) ↔ Embeds Eq (cherry () () ()) t := by
  rw [embeds_node_iff]
  simp only [List.mem_singleton, exists_eq_left]
  apply or_iff_left
  rintro ⟨_, h⟩
  rw [cherry, children_node] at h
  simpa using h.length_le

-- Trees avoiding the cherry are paths.
private theorem embeds_of_not_embeds_cherry {s t : PlaneTree Unit}
    (hs : ¬ Embeds Eq (cherry () () ()) s) (ht : ¬ Embeds Eq (cherry () () ()) t)
    (hle : s.size ≤ t.size) : Embeds Eq s t := by
  induction s generalizing t with
  | step a ss ih =>
    rcases ss with _ | ⟨u, _ | ⟨v, vs⟩⟩
    · rw [← leaf_def]
      exact leaf_embeds t
    · rcases t with ⟨_, _ | ⟨w, _ | ⟨v, vs⟩⟩⟩
      · exact (u.size_pos.ne' (by simpa using hle)).elim
      · refine .node rfl (.cons (ih u List.mem_cons_self
          (mt embeds_cherry_node_singleton_iff.2 hs)
          (mt embeds_cherry_node_singleton_iff.2 ht) ?_) .nil)
        simpa using hle
      · exact (ht (embeds_cherry_node_cons_cons w v vs)).elim
    · exact (hs (embeds_cherry_node_cons_cons u v vs)).elim

-- Trees avoiding the three-node path are stars.
private theorem eq_star_of_not_embeds_pathThree {t : PlaneTree Unit}
    (h : ¬ Embeds Eq pathThree t) :
    ∃ n, t = node () (List.replicate n (leaf ())) := by
  obtain ⟨_, ts⟩ := t
  refine ⟨ts.length, congrArg (node ()) (List.eq_replicate_iff.2 ⟨rfl, fun u hu ↦ ?_⟩)⟩
  refine (eq_leaf_or_edge_embeds u).resolve_right fun he ↦ h ?_
  rw [pathThree]
  exact .node rfl (List.sublistForall₂_iff.2
    ⟨[u], .cons he .nil, List.singleton_sublist.2 hu⟩)

private theorem eq_of_size_le_three {s : PlaneTree Unit} (hs : s.size ≤ 3) :
    s = leaf () ∨ s = edge ∨ s = cherry () () () ∨ s = pathThree := by
  by_cases h : Embeds Eq pathThree s
  · refine .inr (.inr (.inr (h.eq_of_size_le ?_).symm))
    simpa [pathThree, edge] using hs
  obtain ⟨n, rfl⟩ := eq_star_of_not_embeds_pathThree h
  have hn : 1 + n ≤ 3 := by simpa using hs
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  all_goals simp [List.replicate_succ, leaf_def, edge, cherry]

-- After either three-node tree, sizes in a bad sequence strictly decrease.
private theorem length_tail_le_size {s t : PlaneTree Unit} {ts : List (PlaneTree Unit)}
    (hs : s = cherry () () () ∨ s = pathThree)
    (h : (s :: t :: ts).Pairwise (fun u v ↦ ¬ Embeds Eq u v)) : (t :: ts).length ≤ t.size := by
  induction ts generalizing t with
  | nil => simpa using Nat.succ_le_of_lt t.size_pos
  | cons u us ih =>
    have hlen := ih (t := u) (h.sublist (.cons_cons s (.cons t (.refl _))))
    rw [List.length_cons]
    refine Nat.succ_le_of_lt (hlen.trans_lt ?_)
    obtain ⟨ha, hb⟩ := List.pairwise_cons.1 h
    have ht := ha t List.mem_cons_self
    have hu := ha u (by simp)
    refine lt_of_not_ge fun hle ↦ (List.pairwise_cons.1 hb).1 u List.mem_cons_self ?_
    rcases hs with rfl | rfl
    · exact embeds_of_not_embeds_cherry ht hu hle
    · obtain ⟨m, rfl⟩ := eq_star_of_not_embeds_pathThree ht
      obtain ⟨n, rfl⟩ := eq_star_of_not_embeds_pathThree hu
      have hmn : m ≤ n := by simpa using hle
      exact .node rfl ((List.replicate_sublist_replicate _).2 hmn).sublistForall₂

/-- Lengths of bad sequences of one-label trees with at most `i + k` nodes at zero-based
index `i`. A sequence is bad if no earlier tree embeds into a later one. -/
def badLengths (k : ℕ) : Set ℕ :=
  {n | ∃ ts : List (PlaneTree Unit), ts.length = n ∧
    (∀ i : Fin ts.length, (ts.get i).size ≤ i.val + k) ∧
    ts.Pairwise (fun s t ↦ ¬ Embeds Eq s t)}

/-- A length belongs to `badLengths k` exactly when a list of that length meets the size
bound and no earlier tree embeds into any later tree. -/
@[simp] theorem mem_badLengths {k n : ℕ} :
    n ∈ badLengths k ↔ ∃ ts : List (PlaneTree Unit), ts.length = n ∧
      (∀ i : Fin ts.length, (ts.get i).size ≤ i.val + k) ∧
      ts.Pairwise (fun s t ↦ ¬ Embeds Eq s t) := (Iff.rfl)

private theorem le_of_mem_badLengths {k n : ℕ} (hk : k ≤ 3) (hn : n ∈ badLengths k) :
    n ≤ if k = 3 then 5 else k := by
  obtain ⟨ts, rfl, hsize, hbad⟩ := mem_badLengths.1 hn
  rcases ts with _ | ⟨s, ts⟩
  · simp
  have hs : s.size ≤ k := by simpa using hsize 0
  have hbound : k ≤ if k = 3 then 5 else k := by split <;> omega
  cases ts with
  | nil => simpa using (Nat.succ_le_of_lt s.size_pos).trans (hs.trans hbound)
  | cons t ts =>
    have ht : t.size ≤ 1 + k := by simpa using hsize ⟨1, by simp⟩
    obtain ⟨havoid, htail⟩ := List.pairwise_cons.1 hbad
    have hst := havoid t List.mem_cons_self
    rcases eq_of_size_le_three (hs.trans hk) with rfl | rfl | hshape
    · exact (hst (leaf_embeds t)).elim
    · obtain rfl := (eq_leaf_or_edge_embeds t).resolve_right hst
      cases ts with
      | nil => simpa [edge] using hs.trans hbound
      | cons u us =>
        exact ((List.pairwise_cons.1 htail).1 u List.mem_cons_self (leaf_embeds u)).elim
    have hk' : k = 3 := hk.antisymm (by
      rcases hshape with rfl | rfl <;> simpa [cherry, pathThree, edge] using hs)
    rw [ite_eq_left hk', List.length_cons]
    have := length_tail_le_size hshape hbad
    omega

private theorem not_embeds_of_size_lt {s t : PlaneTree Unit} (h : t.size < s.size) :
    ¬ Embeds Eq s t := fun he ↦ h.not_ge he.size_le

/-- With at most `i + 3` nodes at index `i`, the maximum bad sequence length is five. -/
theorem isGreatest_badLengths_three : IsGreatest (badLengths 3) 5 := by
  refine ⟨mem_badLengths.2 ?_, fun _ h ↦ by simpa using le_of_mem_badLengths le_rfl h⟩
  refine ⟨[cherry () () (), node () [pathThree], pathThree, edge, leaf ()], rfl, ?_, ?_⟩
  · simp [Fin.forall_fin_succ, cherry, pathThree, edge]
  · refine List.pairwise_cons.2 ⟨?_, List.Pairwise.imp
      (R := fun u v : PlaneTree Unit ↦ v.size < u.size) not_embeds_of_size_lt ?_⟩
    · have hleaf : ¬ Embeds Eq (cherry () () ()) (leaf ()) :=
        not_embeds_of_size_lt (by simp [cherry])
      simp [edge, embeds_cherry_node_singleton_iff, not_embeds_cherry_pathThree, hleaf]
    · simp [List.pairwise_cons, pathThree, edge]

/-- With at most `i + 2` nodes at index `i`, the maximum bad sequence length is two. -/
theorem isGreatest_badLengths_two : IsGreatest (badLengths 2) 2 := by
  refine ⟨mem_badLengths.2 ⟨[edge, leaf ()], rfl, ?_, ?_⟩,
    fun _ h ↦ by simpa using le_of_mem_badLengths (by decide) h⟩
  · simp [Fin.forall_fin_succ, edge]
  · rw [List.pairwise_pair]
    exact not_embeds_of_size_lt (by simp [edge])

/-- With at most `i + 1` nodes at index `i`, the maximum bad sequence length is one. -/
theorem isGreatest_badLengths_one : IsGreatest (badLengths 1) 1 := by
  refine ⟨mem_badLengths.2 ⟨[leaf ()], rfl, ?_, List.pairwise_singleton _ _⟩,
    fun _ h ↦ by simpa using le_of_mem_badLengths (by decide) h⟩
  simp

end TauCeti.Examples.HomeomorphicEmbedding
