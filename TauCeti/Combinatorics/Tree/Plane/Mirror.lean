/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Contour
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz

/-!
# Mirror images of plane trees and forests

The mirror image of a labelled plane tree reverses the order of the children at every vertex,
without changing any labels. Mirroring is an involution, preserves the number of vertices,
permutes the depth-first degree word, and reverses the contour. The corresponding forest
operation reverses the order of the trees as well as mirroring each tree.

The permutation of degrees implies invariance of product weights in
`TauCeti.Combinatorics.Tree.Plane.Weight`, and hence of simply generated laws in
`TauCeti.Combinatorics.Tree.Plane.SimplyGenerated`.

## Main results

* `PlaneTree.mirror_node`, `PlaneTree.mirror_leaf`, `PlaneForest.mirror_nil`,
  `PlaneForest.mirror_cons` and `PlaneForest.mirror_append` are the characteristic equations;
  `PlaneForest.mirror_eq_reverse_map` expresses forest mirroring using `List.reverse`.
* `mirror_mirror` and `mirror_involutive` show that both mirror operations are involutions.
* `size_mirror` and `PlaneForest.length_mirror` give preservation of size and forest length;
  `degrees_mirror_perm` gives the permutation of depth-first degrees, and `contour_mirror`
  the reversal of the contour, for both trees and forests.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), §1.1, p. 249.
-/

public section

namespace TauCeti

variable {α : Type*}

mutual
/-- The mirror image of a plane tree: keep every label and reverse the order of the children at
every vertex. -/
def PlaneTree.mirror : PlaneTree α → PlaneTree α
  | .node a ts => .node a (PlaneForest.mirror ts)
/-- The mirror image of a plane forest: mirror its trees and put them in reverse order. -/
def PlaneForest.mirror : PlaneForest α → PlaneForest α
  | [] => []
  | t :: ts => PlaneForest.mirror ts ++ [t.mirror]
end

namespace PlaneTree

/-- Mirroring a node preserves its label and mirrors its list of children. -/
@[simp] theorem mirror_node (a : α) (ts : PlaneForest α) :
    (node a ts).mirror = node a (PlaneForest.mirror ts) := by
  rw [PlaneTree.mirror]

/-- Mirroring a leaf gives a leaf with the same label. -/
@[simp] theorem mirror_leaf (a : α) : (leaf a).mirror = leaf a := by
  simp [leaf_def, PlaneForest.mirror]

end PlaneTree

namespace PlaneForest

/-- The mirror of the empty forest is empty. -/
@[simp] theorem mirror_nil : mirror ([] : PlaneForest α) = [] := by
  rw [PlaneForest.mirror]

/-- Mirroring a nonempty forest mirrors the tail, then appends the mirror of its first tree. -/
@[simp] theorem mirror_cons (t : PlaneTree α) (f : PlaneForest α) :
    mirror (t :: f) = mirror f ++ [t.mirror] := by
  rw [PlaneForest.mirror]

/-- The mirror of a forest is the reverse of the list of mirrored trees. -/
theorem mirror_eq_reverse_map (f : PlaneForest α) :
    f.mirror = (f.map PlaneTree.mirror).reverse := by
  induction f with
  | nil => rfl
  | cons t f ih => simp [ih]

/-- Mirroring appended forests reverses the order of the two mirrored blocks. -/
@[simp] theorem mirror_append (f g : PlaneForest α) :
    (f ++ g).mirror = g.mirror ++ f.mirror := by
  simp [mirror_eq_reverse_map, List.map_append, List.reverse_append]

end PlaneForest

namespace PlaneTree

/-- Mirroring a tree twice recovers the tree. -/
@[simp] theorem mirror_mirror (t : PlaneTree α) : t.mirror.mirror = t := by
  induction t with
  | step a ts ih =>
    rw [PlaneTree.mirror_node, PlaneTree.mirror_node]
    congr 1
    rw [PlaneForest.mirror_eq_reverse_map, PlaneForest.mirror_eq_reverse_map, List.map_reverse,
      List.map_map, List.reverse_reverse]
    simpa only [Function.comp_def, List.map_id] using
      (List.map_eq_map_iff (l := ts) (g := id)).mpr (fun s hs ↦ ih s hs)

/-- Tree mirroring is an involution. -/
theorem mirror_involutive : Function.Involutive (mirror : PlaneTree α → PlaneTree α) :=
  mirror_mirror

/-- Mirroring a tree permutes its depth-first degree word; it need not reverse that word. -/
theorem degrees_mirror_perm (t : PlaneTree α) : t.mirror.degrees.Perm t.degrees := by
  induction t with
  | step a ts ih =>
    rw [PlaneTree.mirror_node, PlaneTree.degrees_node, PlaneTree.degrees_node,
      PlaneForest.degrees_eq_flatMap, PlaneForest.mirror_eq_reverse_map, List.length_reverse,
      List.length_map, List.flatMap_reverse, List.flatMap_map, PlaneForest.degrees_eq_flatMap ts]
    apply List.Perm.cons
    exact (List.reverse_perm _).trans (List.Perm.flatMap_left ts fun s hs ↦ by
      simpa only [Function.comp_def] using List.reverse_perm'.mpr (ih s hs))

/-- Mirroring a tree preserves its number of vertices. -/
@[simp] theorem size_mirror (t : PlaneTree α) : t.mirror.size = t.size := by
  rw [← length_degrees, ← length_degrees]
  exact (degrees_mirror_perm t).length_eq

/-- Mirroring a tree reverses its contour. -/
@[simp] theorem contour_mirror (t : PlaneTree α) :
    t.mirror.contour = t.contour.reverse := by
  have hblocks (l : PlaneForest α) (g : PlaneTree α → List ℕ) :
      0 :: l.flatMap (fun t ↦ g t ++ [0]) = (l.flatMap (fun t ↦ 0 :: g t)) ++ [0] := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      simp only [List.flatMap_cons, List.cons_append, List.append_assoc, List.nil_append]
      exact congrArg (fun x ↦ 0 :: (g s ++ x)) ih
  induction t with
  | step a ts ih =>
    rw [PlaneTree.mirror_node, PlaneTree.contour_node, PlaneTree.contour_node,
      PlaneForest.mirror_eq_reverse_map, ← List.map_reverse, List.flatMap_map, List.reverse_cons,
      List.reverse_flatMap, hblocks]
    apply congrArg (· ++ [0])
    apply List.flatMap_congr
    intro s hs
    simp only [Function.comp_def]
    rw [ih s (List.mem_reverse.mp hs), List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_reverse]

end PlaneTree

namespace PlaneForest

/-- Mirroring a forest twice recovers the forest. -/
@[simp] theorem mirror_mirror (f : PlaneForest α) : f.mirror.mirror = f := by
  rw [mirror_eq_reverse_map, mirror_eq_reverse_map, List.map_reverse, List.map_map,
    List.reverse_reverse]
  simpa only [Function.comp_def, List.map_id] using
    (List.map_eq_map_iff (l := f) (g := id)).mpr (fun t _ ↦ PlaneTree.mirror_mirror t)

/-- Forest mirroring is an involution. -/
theorem mirror_involutive : Function.Involutive (mirror : PlaneForest α → PlaneForest α) :=
  mirror_mirror

/-- Mirroring a forest reverses its trees and therefore preserves their number. -/
@[simp] theorem length_mirror (f : PlaneForest α) : f.mirror.length = f.length := by
  rw [mirror_eq_reverse_map, List.length_reverse, List.length_map]

/-- Mirroring a forest permutes its depth-first degree word; it need not reverse that word. -/
theorem degrees_mirror_perm (f : PlaneForest α) :
    f.mirror.degrees.Perm f.degrees := by
  rw [degrees_eq_flatMap, mirror_eq_reverse_map, List.flatMap_reverse, List.flatMap_map,
    degrees_eq_flatMap f]
  exact (List.reverse_perm _).trans (List.Perm.flatMap_left f fun t _ ↦ by
    simpa only [Function.comp_def] using
      List.reverse_perm'.mpr (PlaneTree.degrees_mirror_perm t))

/-- Mirroring a forest preserves its total number of vertices. -/
@[simp] theorem size_mirror (f : PlaneForest α) : f.mirror.size = f.size := by
  rw [← length_degrees, ← length_degrees]
  exact (degrees_mirror_perm f).length_eq

/-- Mirroring a forest reverses its contour. -/
@[simp] theorem contour_mirror (f : PlaneForest α) :
    f.mirror.contour = f.contour.reverse := by
  rw [contour_eq_flatMap, mirror_eq_reverse_map, List.flatMap_reverse, List.flatMap_map]
  simp only [Function.comp_def, PlaneTree.contour_mirror, List.reverse_reverse]
  rw [← contour_eq_flatMap]

end PlaneForest

end TauCeti
