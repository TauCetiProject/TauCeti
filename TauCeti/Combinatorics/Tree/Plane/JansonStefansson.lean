/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import Mathlib.Algebra.Ring.Parity

/-!
# The Janson–Stefánsson bijection

Colour the vertices of a plane tree by the parity of their depth: white at even depth, the root
among them, and black at odd depth. The Janson–Stefánsson bijection `TauCeti.PlaneTree.jsWhite`
rearranges the vertices into another plane tree in which the white vertices are the leaves. If the
children of a white vertex `w` are `b₁, …, bₘ`, they form a chain `b₁, …, bₘ, w` in the new tree:
each `bᵢ` has as children first the roots of the images of the subtrees of its own children, in
order, and then the next vertex of the chain. So a black vertex gains one child, and the image of
the subtree of `w` has the root `b₁`, or `w` when `w` is a leaf.

The vertices keep their labels. For the bijection between unlabelled plane trees, take the type of
labels to be `Unit`.

This bijection reads a tree whose vertices behave differently at even and at odd depth as a tree
with one kind of internal vertex. For the trees that code bipartite planar maps, the black vertices
stand for the faces, and a face of degree `2k` becomes a vertex with `k` children.

## Main results

* `PlaneTree.jsWhite_leaf` and `PlaneTree.jsWhite_node_cons` compute the transformation, and
  `PlaneTree.jsWhite_induction` is the induction principle that follows it.
* `PlaneTree.jsWhite_bijective`: the transformation is a bijection of plane trees.
* `PlaneTree.labels_jsWhite_perm` and `PlaneTree.size_jsWhite`: it preserves the labels, with
  multiplicity, and the number of vertices.
* `PlaneTree.degrees_jsWhite_perm`: up to order, the numbers of children in the image are `0` for
  each white vertex, and one more than the number of children for each black vertex.
  `PlaneTree.count_zero_degrees_jsWhite` and `PlaneTree.count_succ_degrees_jsWhite` count the
  leaves and the vertices with `k + 1` children.

## References

* S. Janson and S. Ö. Stefánsson, *Scaling limits of random planar maps with a unique large face*,
  Ann. Probab. 43 (2015), 1045–1081, §3 and Appendix.
* C. Marzouk, *Scaling limits of random bipartite planar maps with a prescribed degree sequence*,
  Random Structures Algorithms 53 (2018), 448–503, §2.4.
* S. Lichtenstein, Tau Ceti pull request 58992, an earlier formalization of this bijection with an
  explicit inverse. The equations of `PlaneTree.jsWhite`, the induction principle, the statements on
  labels, sizes and numbers of children, and the use of `List.perm_middle` in the two proofs of
  permutations follow it.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  modules `BGW.Multitype.TwoType.JansonStefansson`, `GeometricReduction` and `GeometricDegrees`: a
  related formalization in a W-type encoding; the definitions and proofs here are not adapted from
  it.
-/

public section

namespace TauCeti

namespace PlaneTree

variable {α : Type*}

/-- The **Janson–Stefánsson tree** of a plane tree whose vertices are coloured white at even depth
and black at odd depth. The children of a white vertex, followed by that vertex, become a chain in
which each vertex is the last child of the one before. The earlier children of a black vertex are
the roots of the images of the subtrees of its own children, in order. -/
def jsWhite : PlaneTree α → PlaneTree α
  | node a [] => leaf a
  | node a (node b ws :: bs) => node b (ws.map jsWhite ++ [jsWhite (node a bs)])
termination_by t => t.size
decreasing_by
  · have := size_lt_size_of_mem (a := b) ‹_ ∈ ws›
    simp only [size_node, List.map_cons, List.sum_cons] at this ⊢
    omega
  · simp

/-- A tree with one vertex is its own Janson–Stefánsson tree. -/
@[simp] theorem jsWhite_node_nil (a : α) : (node a []).jsWhite = leaf a := by
  rw [jsWhite]

/-- A tree with one vertex is its own Janson–Stefánsson tree. -/
@[simp] theorem jsWhite_leaf (a : α) : (leaf a).jsWhite = leaf a := by
  rw [leaf_def, jsWhite_node_nil, leaf_def]

/-- The first child `b` of the root becomes the root. Its children are the roots of the images of
the subtrees of its own children, followed by the root of the image of the tree without `b` and its
descendants. -/
@[simp] theorem jsWhite_node_cons (a : α) (b : PlaneTree α) (bs : PlaneForest α) :
    (node a (b :: bs)).jsWhite =
      node b.label (b.children.map jsWhite ++ [(node a bs).jsWhite]) := by
  cases b
  rw [jsWhite, label_node, children_node]

/-- The root of the Janson–Stefánsson tree has the label of the first child of the original root, or
the label of the original root when that root has no child. -/
@[simp] theorem label_jsWhite (t : PlaneTree α) :
    t.jsWhite.label = t.children.head?.elim t.label label := by
  obtain ⟨a, _ | ⟨b, bs⟩⟩ := t <;> simp

/-- The root of the Janson–Stefánsson tree has one child more than the first child of the original
root, and no child when the original root has none. -/
@[simp] theorem length_children_jsWhite (t : PlaneTree α) :
    t.jsWhite.children.length = t.children.head?.elim 0 fun b ↦ b.children.length + 1 := by
  obtain ⟨a, _ | ⟨b, bs⟩⟩ := t <;> simp

/-- Induction along the Janson–Stefánsson construction. A tree with at least two vertices is
`node a (node b ws :: bs)`; its case may use the statement for the subtrees `ws` of the children of
the first child `b` of the root, and for the tree `node a bs` that is left without `b` and its
descendants. -/
@[elab_as_elim]
theorem jsWhite_induction {motive : PlaneTree α → Prop} (leaf : ∀ a, motive (.leaf a))
    (node_cons : ∀ a b ws bs, (∀ w ∈ ws, motive w) → motive (node a bs) →
      motive (node a (node b ws :: bs))) (t : PlaneTree α) : motive t := by
  induction t using jsWhite.induct with
  | case1 a => exact leaf_def a ▸ leaf a
  | case2 a b ws bs hws hbs => exact node_cons a b ws bs hws hbs

/-! ### Bijectivity -/

/-- A plane tree is determined by its Janson–Stefánsson tree. -/
theorem jsWhite_injective : Function.Injective (jsWhite : PlaneTree α → PlaneTree α) := by
  intro s t h
  induction s using jsWhite_induction generalizing t with
  | leaf a =>
    obtain ⟨a', _ | ⟨b', bs'⟩⟩ := t <;> simp_all [leaf_def]
  | node_cons a b ws bs hws hbs =>
    obtain ⟨a', _ | ⟨⟨b', ws'⟩, bs'⟩⟩ := t
    · simp [leaf_def] at h
    · simp only [jsWhite_node_cons, label_node, children_node, node.injEq,
        List.append_singleton_inj] at h
      obtain ⟨rfl, hmap, hlast⟩ := h
      obtain ⟨rfl, rfl⟩ := node.inj (hbs hlast)
      have hlen : ws.length = ws'.length := by simpa using congrArg List.length hmap
      obtain rfl : ws = ws' := List.ext_getElem hlen fun i hi hi' ↦
        hws _ (List.getElem_mem hi) (by simpa [hi, hi'] using congrArg (·[i]?) hmap)
      rfl

-- `simp↓`: compare the original trees before `jsWhite_node_cons` expands a node.
/-- Two plane trees have the same Janson–Stefánsson tree exactly when they are equal. -/
@[simp, simp↓] theorem jsWhite_inj {s t : PlaneTree α} : s.jsWhite = t.jsWhite ↔ s = t :=
  jsWhite_injective.eq_iff

/-- Every plane tree is a Janson–Stefánsson tree. -/
theorem jsWhite_surjective : Function.Surjective (jsWhite : PlaneTree α → PlaneTree α) := by
  intro t
  induction t with
  | step b ts ih =>
    obtain rfl | ⟨ts, t, rfl⟩ := List.eq_nil_or_concat ts
    · exact ⟨leaf b, by simp [leaf_def]⟩
    · obtain ⟨⟨a, bs⟩, rfl⟩ := ih t (by simp)
      obtain ⟨ws, rfl⟩ : ts ∈ Set.range (List.map jsWhite) := by
        rw [Set.range_list_map]
        exact fun s hs ↦ ih s (by simp [hs])
      exact ⟨node a (node b ws :: bs), by simp⟩

/-- **The Janson–Stefánsson bijection**: every plane tree is the Janson–Stefánsson tree of exactly
one plane tree. -/
theorem jsWhite_bijective : Function.Bijective (jsWhite : PlaneTree α → PlaneTree α) :=
  ⟨jsWhite_injective, jsWhite_surjective⟩

/-! ### Labels and numbers of children -/

/-- The Janson–Stefánsson tree has the same labels, with the same multiplicities. Their depth-first
order can differ. -/
theorem labels_jsWhite_perm (t : PlaneTree α) : t.jsWhite.labels.Perm t.labels := by
  induction t using jsWhite_induction with
  | leaf a => simp
  | node_cons a b ws bs hws hbs =>
    calc (node a (node b ws :: bs)).jsWhite.labels
      _ = b :: ws.flatMap (fun w ↦ w.jsWhite.labels) ++ (node a bs).jsWhite.labels := by
        simp [List.flatMap_map]
      _ |>.Perm (b :: ws.flatMap labels ++ a :: bs.flatMap labels) := by
        simpa using (List.Perm.flatMap_left ws hws).append hbs
      _ |>.Perm (node a (node b ws :: bs)).labels := by
        simpa using List.perm_middle (l₁ := b :: ws.flatMap labels)

-- `simp↓`: use the size of the original tree before `jsWhite_node_cons` expands a node.
/-- The Janson–Stefánsson tree has as many vertices as the original tree. -/
@[simp, simp↓] theorem size_jsWhite (t : PlaneTree α) : t.jsWhite.size = t.size := by
  simpa using t.labels_jsWhite_perm.length_eq

/-- The numbers of children of the vertices of the Janson–Stefánsson tree are, up to order, `0` for
each vertex of even depth of the original tree, and one more than the number of children for each
vertex of odd depth. -/
theorem degrees_jsWhite_perm (t : PlaneTree α) :
    t.jsWhite.degrees.Perm
      (t.vertices.map fun u ↦ if Even u.length then 0 else t.degreeAt u + 1) := by
  induction t using jsWhite_induction with
  | leaf a => simp
  | node_cons a b ws bs hws hbs =>
    -- The value read at a vertex is a function `f` of its depth and its number of children.
    let f (n k : ℕ) : ℕ := if Even n then 0 else k + 1
    have hf (n k : ℕ) : f (n + 1 + 1) k = f n k := by simp [f, Nat.even_add_one]
    let mid := ws.flatMap fun w ↦ w.vertices.map fun u ↦ f u.length (w.degreeAt u)
    let rest := bs.flatMap fun c ↦ c.vertices.map fun u ↦ f (u.length + 1) (c.degreeAt u)
    have hbs' : (node a bs).jsWhite.degrees.Perm (f 0 bs.length :: rest) :=
      hbs.trans (.of_eq (map_length_degreeAt_vertices_node f a bs))
    calc (node a (node b ws :: bs)).jsWhite.degrees
      _ = (ws.length + 1) :: ws.flatMap (fun w ↦ w.jsWhite.degrees) ++
            (node a bs).jsWhite.degrees := by
        simp [PlaneForest.degrees_eq_flatMap, List.flatMap_map]
      _ |>.Perm ((ws.length + 1) :: mid ++ f 0 bs.length :: rest) :=
        ((List.Perm.flatMap_left ws hws).cons _).append hbs'
      _ |>.Perm (f 0 bs.length :: ((ws.length + 1) :: mid ++ rest)) :=
        List.perm_middle
      _ = (node a (node b ws :: bs)).vertices.map fun u ↦
            f u.length ((node a (node b ws :: bs)).degreeAt u) := by
        rw [map_length_degreeAt_vertices_node, List.flatMap_cons,
          map_length_degreeAt_vertices_node fun n ↦ f (n + 1)]
        simp [hf, f, mid, rest]

/-- The leaves of the Janson–Stefánsson tree are as many as the vertices of even depth of the
original tree. -/
@[simp] theorem count_zero_degrees_jsWhite (t : PlaneTree α) :
    t.jsWhite.degrees.count 0 = t.vertices.countP fun u ↦ Even u.length := by
  rw [t.degrees_jsWhite_perm.count_eq, List.count_eq_countP, List.countP_map]
  exact List.countP_congr fun u _ ↦ by simp

/-- The vertices with `k + 1` children of the Janson–Stefánsson tree are as many as the vertices of
odd depth with `k` children of the original tree. -/
@[simp] theorem count_succ_degrees_jsWhite (t : PlaneTree α) (k : ℕ) :
    t.jsWhite.degrees.count (k + 1) =
      t.vertices.countP fun u ↦ Odd u.length ∧ t.degreeAt u = k := by
  rw [t.degrees_jsWhite_perm.count_eq, List.count_eq_countP, List.countP_map]
  refine List.countP_congr fun u _ ↦ ?_
  by_cases hu : Even u.length <;> simp [hu, ← Nat.not_even_iff_odd]

end PlaneTree

end TauCeti
