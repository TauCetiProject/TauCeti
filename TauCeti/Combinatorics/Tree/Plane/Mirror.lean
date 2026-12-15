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

Mirroring does not reverse the depth-first height function, so no height-transfer statement
is made.

The permutation of degrees implies invariance of product weights in
`TauCeti.Combinatorics.Tree.Plane.Weight`, and hence of simply generated laws in
`TauCeti.Combinatorics.Tree.Plane.SimplyGenerated`.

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

private theorem mirror_mirror_tree (t : PlaneTree α) : t.mirror.mirror = t := by
  induction t with
  | step a ts ih =>
    rw [PlaneTree.mirror_node, PlaneTree.mirror_node]
    congr 1
    rw [mirror_eq_reverse_map, mirror_eq_reverse_map, List.map_reverse, List.map_map,
      List.reverse_reverse]
    simpa only [Function.comp_def, List.map_id] using
      (List.map_congr_left (l := ts) (f := fun s : PlaneTree α ↦ s.mirror.mirror)
        (g := id) fun s hs ↦ ih s hs)

/-- Mirroring a forest twice recovers the forest. -/
@[simp] theorem mirror_mirror (f : PlaneForest α) : f.mirror.mirror = f := by
  rw [mirror_eq_reverse_map, mirror_eq_reverse_map, List.map_reverse, List.map_map,
    List.reverse_reverse]
  simpa only [Function.comp_def, List.map_id] using
    (List.map_congr_left (l := f) (f := fun t : PlaneTree α ↦ t.mirror.mirror)
      (g := id) fun t _ ↦ mirror_mirror_tree t)

/-- Forest mirroring is an involution. -/
theorem mirror_involutive : Function.Involutive (mirror : PlaneForest α → PlaneForest α) :=
  mirror_mirror

/-- Mirroring a forest reverses its trees and therefore preserves their number. -/
@[simp] theorem length_mirror (f : PlaneForest α) : f.mirror.length = f.length := by
  rw [mirror_eq_reverse_map, List.length_reverse, List.length_map]

private theorem degrees_mirror_perm_tree (t : PlaneTree α) :
    t.mirror.degrees.Perm t.degrees := by
  induction t with
  | step a ts ih =>
    rw [PlaneTree.mirror_node, PlaneTree.degrees_node, PlaneTree.degrees_node,
      degrees_eq_flatMap, mirror_eq_reverse_map, List.length_reverse, List.length_map,
      List.flatMap_reverse, List.flatMap_map, degrees_eq_flatMap ts]
    apply List.Perm.cons
    exact (List.reverse_perm _).trans (List.Perm.flatMap_left ts fun s hs ↦ by
      simpa only [Function.comp_def] using List.reverse_perm'.mpr (ih s hs))

private theorem degrees_mirror_perm_aux (f : PlaneForest α) :
    f.mirror.degrees.Perm f.degrees := by
  induction f with
  | nil => simp
  | cons t f ih =>
    simp only [mirror_cons, degrees_append, degrees_cons, degrees_nil, List.append_nil]
    exact (ih.append (degrees_mirror_perm_tree t)).trans List.perm_append_comm

/-- Mirroring a forest preserves its total number of vertices. -/
@[simp] theorem size_mirror (f : PlaneForest α) : f.mirror.size = f.size := by
  rw [← length_degrees, ← length_degrees]
  exact (degrees_mirror_perm_aux f).length_eq

/-- Mirroring a forest permutes its depth-first degree word; it need not reverse that word. -/
theorem degrees_mirror_perm (f : PlaneForest α) :
    f.mirror.degrees.Perm f.degrees :=
  degrees_mirror_perm_aux f

private theorem contour_mirror_tree (t : PlaneTree α) :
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
      mirror_eq_reverse_map, ← List.map_reverse, List.flatMap_map, List.reverse_cons,
      List.reverse_flatMap, hblocks]
    apply congrArg (· ++ [0])
    apply List.flatMap_congr
    intro s hs
    simp only [Function.comp_def]
    rw [ih s (List.mem_reverse.mp hs), List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_reverse]

/-- Mirroring a forest reverses its contour. -/
@[simp] theorem contour_mirror (f : PlaneForest α) :
    f.mirror.contour = f.contour.reverse := by
  rw [contour_eq_flatMap, mirror_eq_reverse_map, List.flatMap_reverse, List.flatMap_map]
  simp only [Function.comp_def, contour_mirror_tree, List.reverse_reverse]
  rw [← contour_eq_flatMap]

end PlaneForest

namespace PlaneTree

/-- Mirroring a tree twice recovers the tree. -/
@[simp] theorem mirror_mirror (t : PlaneTree α) : t.mirror.mirror = t :=
  PlaneForest.mirror_mirror_tree t

/-- Tree mirroring is an involution. -/
theorem mirror_involutive : Function.Involutive (mirror : PlaneTree α → PlaneTree α) :=
  mirror_mirror

/-- Mirroring a tree preserves its number of vertices. -/
@[simp] theorem size_mirror (t : PlaneTree α) : t.mirror.size = t.size := by
  rw [← length_degrees, ← length_degrees]
  exact (PlaneForest.degrees_mirror_perm_tree t).length_eq

/-- Mirroring a tree permutes its depth-first degree word; it need not reverse that word. -/
theorem degrees_mirror_perm (t : PlaneTree α) : t.mirror.degrees.Perm t.degrees :=
  PlaneForest.degrees_mirror_perm_tree t

/-- Mirroring a tree reverses its contour. -/
@[simp] theorem contour_mirror (t : PlaneTree α) :
    t.mirror.contour = t.contour.reverse :=
  PlaneForest.contour_mirror_tree t

end PlaneTree

end TauCeti
