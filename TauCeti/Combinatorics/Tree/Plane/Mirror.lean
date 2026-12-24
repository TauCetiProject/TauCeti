/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Contour
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
import Mathlib.Data.List.Flatten

/-!
# Mirror images of plane trees and forests

The mirror image of a labelled plane tree reverses the order of the children at every vertex,
without changing any labels. Mirroring is an involution, preserves the number of vertices,
permutes the depth-first degree word, and reverses the contour. The corresponding forest
operation reverses the order of the trees as well as mirroring each tree.

The permutation of degrees implies invariance of product weights in
`TauCeti.Combinatorics.Tree.Plane.Weight`, and hence of simply generated laws in
`TauCeti.Combinatorics.Tree.Plane.SimplyGenerated.Basic`.

## Main results

* `PlaneTree.mirror_node`, `PlaneTree.mirror_leaf`, `PlaneTree.label_mirror`,
  `PlaneTree.children_mirror`, `PlaneForest.mirror_nil`, `PlaneForest.mirror_cons` and
  `PlaneForest.mirror_append` are the characteristic equations;
  `PlaneForest.mirror_eq_reverse_map` expresses forest mirroring using `List.reverse`, and
  `PlaneForest.mem_mirror` characterizes membership in a mirrored forest.
* `mirror_mirror` and `mirror_involutive` show that both mirror operations are involutions.
* `size_mirror` and `PlaneForest.length_mirror` give preservation of size and forest length;
  `degrees_mirror_perm` gives the permutation of depth-first degrees, and `contour_mirror`
  the reversal of the contour, for both trees and forests.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), §1.1, p. 249, for
  the contour of a plane tree.
* I. Kortchemski, *random-trees-lean* v1.0.1, module `BGW.Tree.Mirror`, declarations
  `BGW.PlaneTree.mirror`, `BGW.PlaneTree.mirror_mirror` and `BGW.PlaneTree.size_mirror`, and module
  `BGW.StableTrees.ExactContourMirror`, theorem `BGW.PlaneTree.contour_mirror`: an earlier Lean
  formalization of the mirror image in a W-type encoding; the definitions and proofs here are not
  adapted from it.
-/

public section

namespace TauCeti

variable {α : Type*}

/-- The mirror image of a plane tree: keep every label and reverse the order of the children at
every vertex. -/
def PlaneTree.mirror : PlaneTree α → PlaneTree α
  | .node a ts => .node a (ts.map PlaneTree.mirror).reverse
/-- The mirror image of a plane forest: mirror its trees and put them in reverse order. -/
def PlaneForest.mirror (f : PlaneForest α) : PlaneForest α := (f.map PlaneTree.mirror).reverse

namespace PlaneTree

/-- Mirroring a node preserves its label and mirrors its list of children. -/
@[simp] theorem mirror_node (a : α) (ts : PlaneForest α) :
    (node a ts).mirror = node a (PlaneForest.mirror ts) := by
  rw [PlaneTree.mirror, PlaneForest.mirror]

/-- Mirroring a tree preserves its root label. -/
@[simp] theorem label_mirror (t : PlaneTree α) : t.mirror.label = t.label := by
  cases t
  simp

/-- Mirroring a tree mirrors its list of children. -/
@[simp] theorem children_mirror (t : PlaneTree α) :
    t.mirror.children = PlaneForest.mirror t.children := by
  cases t
  simp

end PlaneTree

namespace PlaneForest

/-- The mirror of the empty forest is empty. -/
@[simp] theorem mirror_nil : mirror ([] : PlaneForest α) = [] := by
  simp [PlaneForest.mirror]

end PlaneForest

namespace PlaneTree

/-- Mirroring a leaf gives a leaf with the same label. -/
@[simp] theorem mirror_leaf (a : α) : (leaf a).mirror = leaf a := by
  simp [leaf_def]

end PlaneTree

namespace PlaneForest

/-- Mirroring a nonempty forest mirrors the tail, then appends the mirror of its first tree. -/
@[simp] theorem mirror_cons (t : PlaneTree α) (f : PlaneForest α) :
    mirror (t :: f) = mirror f ++ [t.mirror] := by
  simp [PlaneForest.mirror, List.map_cons, List.reverse_cons]

/-- The mirror of a forest is the reverse of the list of mirrored trees. -/
theorem mirror_eq_reverse_map (f : PlaneForest α) :
    f.mirror = (f.map PlaneTree.mirror).reverse := (rfl)

/-- Mirroring appended forests reverses the order of the two mirrored blocks. -/
@[simp] theorem mirror_append (f g : PlaneForest α) :
    (f ++ g).mirror = g.mirror ++ f.mirror := by
  simp [mirror_eq_reverse_map, List.map_append, List.reverse_append]

end PlaneForest

mutual
/-- Mirroring a tree twice recovers the tree. -/
@[simp] theorem PlaneTree.mirror_mirror : ∀ t : PlaneTree α, t.mirror.mirror = t
  | .node a ts => by simp [PlaneForest.mirror_mirror]

/-- Mirroring a forest twice recovers the forest. -/
@[simp] theorem PlaneForest.mirror_mirror : ∀ f : PlaneForest α, f.mirror.mirror = f
  | [] => by simp
  | t :: ts => by simp [PlaneTree.mirror_mirror, PlaneForest.mirror_mirror]
end

namespace PlaneTree

/-- Tree mirroring is an involution. -/
theorem mirror_involutive : Function.Involutive (mirror : PlaneTree α → PlaneTree α) :=
  mirror_mirror

/-- Mirroring trees is injective. -/
@[simp] theorem mirror_inj {s t : PlaneTree α} : s.mirror = t.mirror ↔ s = t :=
  mirror_involutive.injective.eq_iff

end PlaneTree

namespace PlaneForest

/-- A tree belongs to the mirror of a forest exactly when its mirror belongs to the forest. -/
@[simp] theorem mem_mirror {s : PlaneTree α} {f : PlaneForest α} : s ∈ f.mirror ↔ s.mirror ∈ f := by
  rw [mirror_eq_reverse_map, List.mem_reverse]
  exact List.mem_map_of_involutive PlaneTree.mirror_involutive

/-- Forest mirroring is an involution. -/
theorem mirror_involutive : Function.Involutive (mirror : PlaneForest α → PlaneForest α) :=
  mirror_mirror

/-- Mirroring forests is injective. -/
@[simp] theorem mirror_inj {s t : PlaneForest α} : s.mirror = t.mirror ↔ s = t :=
  mirror_involutive.injective.eq_iff

/-- Mirroring a forest preserves its number of trees. -/
@[simp, simp↓] theorem length_mirror (f : PlaneForest α) : f.mirror.length = f.length := by
  rw [mirror_eq_reverse_map, List.length_reverse, List.length_map]

end PlaneForest

mutual
/-- Mirroring a tree permutes its depth-first degree word; it need not reverse that word. -/
theorem PlaneTree.degrees_mirror_perm : ∀ t : PlaneTree α, t.mirror.degrees.Perm t.degrees
  | .node a ts => by
    simp only [PlaneTree.mirror_node, PlaneTree.degrees_node, PlaneForest.length_mirror]
    exact List.Perm.cons _ (PlaneForest.degrees_mirror_perm ts)

/-- Mirroring a forest permutes its depth-first degree word; it need not reverse that word. -/
theorem PlaneForest.degrees_mirror_perm : ∀ f : PlaneForest α, f.mirror.degrees.Perm f.degrees
  | [] => by simp
  | t :: ts => by
    simp only [PlaneForest.mirror_cons, PlaneForest.degrees_append,
      PlaneForest.degrees_singleton]
    rw [PlaneForest.degrees_cons]
    exact ((PlaneForest.degrees_mirror_perm ts).append
      (PlaneTree.degrees_mirror_perm t)).trans List.perm_append_comm
end

namespace PlaneTree

/-- Mirroring a tree preserves its number of vertices. -/
@[simp, simp↓] theorem size_mirror (t : PlaneTree α) : t.mirror.size = t.size := by
  rw [← length_degrees, ← length_degrees]
  exact (degrees_mirror_perm t).length_eq

end PlaneTree

namespace PlaneForest

/-- Mirroring a forest preserves its total number of vertices. -/
@[simp, simp↓] theorem size_mirror (f : PlaneForest α) : f.mirror.size = f.size := by
  rw [← length_degrees, ← length_degrees]
  exact (degrees_mirror_perm f).length_eq

end PlaneForest

namespace PlaneTree

-- `simp↓`: apply contour reversal before `mirror_node` expands a mirrored constructor.
/-- Mirroring a tree reverses its contour. -/
@[simp, simp↓] theorem contour_mirror (t : PlaneTree α) : t.mirror.contour = t.contour.reverse := by
  induction t with
  | step a ts ih =>
    simp only [mirror_node, contour_node, PlaneForest.mirror_eq_reverse_map, ← List.map_reverse,
      List.flatMap_map, List.reverse_cons, List.reverse_flatMap]
    have hblocks (L : List (PlaneTree α)) (g : PlaneTree α → List ℕ) :
        0 :: L.flatMap (fun x ↦ g x ++ [0]) = L.flatMap (fun x ↦ 0 :: g x) ++ [0] := by
      simpa only [← List.flatMap_def, List.map_map, Function.comp_def,
        List.singleton_append] using List.append_flatten_map_append (L.map g) [0]
    rw [hblocks ts.reverse (fun t : PlaneTree α ↦ t.mirror.contour.map Nat.succ)]
    refine congrArg (· ++ [0]) (List.flatMap_congr fun s hs ↦ ?_)
    simp only [Function.comp_apply, ih s (List.mem_reverse.mp hs), List.reverse_concat,
      List.map_reverse]

end PlaneTree

namespace PlaneForest

/-- Mirroring a forest reverses its contour. -/
@[simp, simp↓]
theorem contour_mirror (f : PlaneForest α) : f.mirror.contour = f.contour.reverse := by
  induction f with
  | nil => simp
  | cons t f ih => simp [ih, List.reverse_append]

end PlaneForest

end TauCeti
