/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz

/-!
# The Janson–Stefánsson bijection of plane trees

Colour the vertices of a plane tree alternately, with a white root. At each white vertex,
make its black children into a chain ending at their parent. Each black vertex takes as
children the roots of the recursively transformed subtrees of its white children, in order,
followed by the next vertex on the chain. This makes white vertices into leaves and turns
the total degrees of black vertices into offspring counts. Thus the face degrees encoded
by a mobile can be read from a single Łukasiewicz word.

The transformation `TauCeti.PlaneTree.jsWhite` carries arbitrary labels along with their
vertices. The inverse `TauCeti.PlaneTree.jsExpand` recovers the chains by following last
children. Take the label type to be `Unit` for the bijection on tree shapes.

## References

* S. Janson and S. Ö. Stefánsson, *Scaling limits of random planar maps with a unique large
  face*, §3 and Appendix.
* C. Marzouk, *Scaling limits of random bipartite planar maps with a prescribed degree
  sequence*, §2.4.
* Related formalization on W-types: I. Kortchemski, random-trees-lean v1.0.1,
  `BGW.Multitype.TwoType.JansonStefansson`, `GeometricReduction` and `GeometricDegrees`.
-/

public section

namespace TauCeti

variable {α : Type*}

mutual
/-- The Janson–Stefánsson tree of an alternating tree with a white root. -/
def PlaneTree.jsWhite : PlaneTree α → PlaneTree α
  | .node a bs => PlaneForest.jsChain bs a

/-- The rightmost chain of black siblings, ending at their white parent labelled `a`. -/
def PlaneForest.jsChain : PlaneForest α → α → PlaneTree α
  | [], a => .leaf a
  | .node b ws :: bs, a => .node b (ws.map PlaneTree.jsWhite ++ [PlaneForest.jsChain bs a])
end

namespace PlaneForest

@[simp] theorem jsChain_nil (a : α) : jsChain [] a = .leaf a := by
  rw [jsChain]

/-- A black vertex keeps the transformed trees of its white children in order and
gains the rest of the chain as its last child. -/
@[simp] theorem jsChain_cons (a : α) (b : PlaneTree α) (bs : PlaneForest α) :
    jsChain (b :: bs) a = .node b.label (b.children.map PlaneTree.jsWhite ++ [jsChain bs a]) := by
  cases b
  rw [jsChain, PlaneTree.label_node, PlaneTree.children_node]

end PlaneForest

namespace PlaneTree

-- Keep this rewrite explicit so that simp can apply the jsWhite lemmas to nodes
-- even when their list of children is unknown.
theorem jsWhite_node (a : α) (bs : PlaneForest α) :
    (node a bs).jsWhite = PlaneForest.jsChain bs a := by
  rw [jsWhite]

@[simp] theorem jsWhite_leaf (a : α) : (leaf a).jsWhite = leaf a := by
  rw [leaf_def, jsWhite_node, PlaneForest.jsChain_nil, leaf_def]

/-- An empty child list terminates the sibling chain at the original white leaf. -/
@[simp] theorem jsWhite_node_nil (a : α) : (node a []).jsWhite = leaf a := by
  rw [← leaf_def, jsWhite_leaf]

/-- The first black child becomes the root, with the transformed remainder of the tree
as its last child. -/
@[simp] theorem jsWhite_node_cons (a : α) (b : PlaneTree α) (bs : PlaneForest α) :
    (node a (b :: bs)).jsWhite =
      node b.label (b.children.map jsWhite ++ [(node a bs).jsWhite]) := by
  rw [jsWhite_node, PlaneForest.jsChain_cons, jsWhite_node]

/-- The transformed root carries the first black child's label, or the original label for a leaf. -/
@[simp] theorem label_jsWhite (t : PlaneTree α) :
    t.jsWhite.label = t.children.head?.elim t.label (fun b ↦ b.label) := by
  cases t with
  | node a bs => cases bs <;> simp

/-- The transformed root has the total degree of the first black child, or zero for a leaf. -/
@[simp] theorem length_children_jsWhite (t : PlaneTree α) :
    t.jsWhite.children.length = t.children.head?.elim 0 (fun b ↦ b.children.length + 1) := by
  cases t with
  | node a bs => cases bs <;> simp

/-- The inverse Janson–Stefánsson transformation. At each internal node the expanded last
child supplies the white parent and the remaining black siblings. -/
def jsExpand : PlaneTree α → PlaneTree α
  | node b ts =>
    let es := ts.map jsExpand
    match es.getLast? with
    | none => leaf b
    | some t => node t.label (node b es.dropLast :: t.children)

@[simp] theorem jsExpand_leaf (a : α) : (leaf a).jsExpand = leaf a := by
  simp [leaf_def, jsExpand]

/-- An empty child list gives a white leaf, just as in the forward transformation. -/
@[simp] theorem jsExpand_node_nil (a : α) : (node a []).jsExpand = leaf a := by
  rw [← leaf_def, jsExpand_leaf]

/-- Expanding a nonleaf prepends one black child to the children of the recovered root. -/
@[simp] theorem jsExpand_node_append_singleton (b : α) (ts : PlaneForest α) (t : PlaneTree α) :
    (node b (ts ++ [t])).jsExpand =
      node t.jsExpand.label (node b (ts.map jsExpand) :: t.jsExpand.children) := by
  simp [jsExpand]

/-- With only the chain successor as a child, the recovered black vertex is a leaf. -/
@[simp] theorem jsExpand_node_singleton (b : α) (t : PlaneTree α) :
    (node b [t]).jsExpand = node t.jsExpand.label (leaf b :: t.jsExpand.children) := by
  simpa only [List.nil_append, List.map_nil, leaf_def] using jsExpand_node_append_singleton b [] t

/-- With at least two children, all but the last expand to children of the black vertex. -/
@[simp] theorem jsExpand_node_cons_cons (b : α) (s t : PlaneTree α) (ts : PlaneForest α) :
    (node b (s :: t :: ts)).jsExpand =
      let u := ((t :: ts).getLast (by simp)).jsExpand
      node u.label (node b (s.jsExpand :: (t :: ts).dropLast.map jsExpand) :: u.children) := by
  conv_lhs => rw [← List.dropLast_concat_getLast (List.cons_ne_nil t ts)]
  rw [← List.cons_append, jsExpand_node_append_singleton, List.map_cons]

/-- Induction along the Janson–Stefánsson decomposition. In the nonleaf case one may
recurse on the white grandchildren below the first black child, and on the tree left
after removing that child and its descendants. -/
@[elab_as_elim]
theorem jsWhite_induction_on {P : PlaneTree α → Prop} (t : PlaneTree α)
    (nil : ∀ a, P (node a []))
    (cons : ∀ a b ws bs, (∀ w ∈ ws, P w) → P (node a bs) → P (node a (node b ws :: bs))) :
    P t := by
  induction t using jsWhite.induct (motive2 := fun bs a ↦ P (node a bs)) with
  | case1 _ _ ih => exact ih
  | case2 a => exact nil a
  | case3 b ws bs a hw hb => exact cons a b ws bs hw hb

-- Use cancellation, size and degree counts before expanding a known child list
-- and after simplifying an application of jsEquiv to jsWhite.
/-- Expanding the Janson–Stefánsson image recovers the original alternating tree. -/
@[simp, simp↓] theorem jsExpand_jsWhite (t : PlaneTree α) : t.jsWhite.jsExpand = t := by
  induction t using jsWhite_induction_on with
  | nil => simp [← leaf_def]
  | cons a b ws bs hw hb =>
    have hs : (ws.map jsWhite).map jsExpand = ws := by
      rw [List.map_map]
      exact (List.map_congr_left hw).trans (List.map_id _)
    simp only [jsWhite_node_cons, label_node, children_node, jsExpand_node_append_singleton, hb, hs]

/-- Applying the Janson–Stefánsson transformation after expansion recovers the starting tree. -/
@[simp, simp↓] theorem jsWhite_jsExpand (t : PlaneTree α) : t.jsExpand.jsWhite = t := by
  induction t with
  | step b ts ih =>
    induction ts using List.reverseRecOn with
    | nil => simp [← leaf_def]
    | append_singleton ts t _ =>
      have ht := ih t (by simp)
      have hs : (ts.map jsExpand).map jsWhite = ts := by
        rw [List.map_map]
        exact (List.map_congr_left fun s h ↦ ih s (by simp [h])).trans (List.map_id _)
      simp only [jsExpand_node_append_singleton, jsWhite_node_cons, label_node, children_node,
        hs, node_label_children, ht]

/-- The Janson–Stefánsson equivalence of plane trees with vertex labels in `α`. -/
def jsEquiv : Equiv.Perm (PlaneTree α) where
  toFun := jsWhite
  invFun := jsExpand
  left_inv := jsExpand_jsWhite
  right_inv := jsWhite_jsExpand

@[simp] theorem jsEquiv_apply (t : PlaneTree α) : jsEquiv t = t.jsWhite := (rfl)

@[simp] theorem jsEquiv_symm_apply (t : PlaneTree α) : jsEquiv.symm t = t.jsExpand := (rfl)

/-- The Janson–Stefánsson transformation is bijective on plane trees. -/
theorem jsWhite_bijective : Function.Bijective (jsWhite : PlaneTree α → PlaneTree α) :=
  jsEquiv.bijective

/-! ### Degrees of the transformed tree -/

/-- The multiset of labels is unchanged by the Janson–Stefánsson transformation. -/
theorem labels_jsWhite_perm (t : PlaneTree α) : t.jsWhite.labels.Perm t.labels := by
  induction t using jsWhite_induction_on with
  | nil => simp [← leaf_def]
  | cons a b ws bs hw hb =>
    simp only [jsWhite_node_cons, label_node, children_node, labels_node, List.flatMap_append,
      List.flatMap_map, List.flatMap_singleton]
    refine ((List.Perm.flatMap_left ws hw |>.append hb).cons b).trans ?_
    simp only [List.flatMap_cons, labels_node, List.cons_append]
    exact List.perm_middle (l₁ := _ :: _)

/-- The transformation preserves the number of vertices. -/
@[simp, simp↓] theorem size_jsWhite (t : PlaneTree α) : t.jsWhite.size = t.size := by
  simpa only [length_labels] using t.labels_jsWhite_perm.length_eq

@[simp, simp↓] theorem size_jsExpand (t : PlaneTree α) : t.jsExpand.size = t.size := by
  simpa only [jsWhite_jsExpand] using (size_jsWhite t.jsExpand).symm

-- Record the new offspring counts in the original vertex order, with the root at depth i.
private def jsDegrees (t : PlaneTree α) (i : ℕ) : List ℕ :=
  t.vertices.map fun u ↦ if (u.length + i) % 2 = 0 then 0 else t.degreeAt u + 1

private theorem jsDegrees_node (a : α) (ts : PlaneForest α) (i : ℕ) :
    jsDegrees (node a ts) i =
      (if i % 2 = 0 then 0 else ts.length + 1) :: ts.flatMap fun t ↦ jsDegrees t (i + 1) := by
  let f (u : List ℕ) (d : ℕ) := if (u.length + i) % 2 = 0 then 0 else d + 1
  -- Pair the address list with the degree word, so the two split at the same child.
  have he : jsDegrees (node a ts) i =
      List.zipWith f (node a ts).vertices ((node a ts).vertices.map (node a ts).degreeAt) := by
    rw [List.zipWith_map_right, List.zipWith_self]
    rfl
  rw [he, map_degreeAt_vertices_node, vertices_node, List.zipWith_cons_cons]
  congr 1
  · simp [f]
  clear he
  suffices ∀ j, List.zipWith f (PlaneForest.verticesFrom ts j)
      (ts.flatMap fun t ↦ t.vertices.map t.degreeAt) =
      ts.flatMap (fun t ↦ jsDegrees t (i + 1)) from this 1
  intro j
  induction ts generalizing j with
  | nil => simp
  | cons t ts ih =>
    simp only [PlaneForest.verticesFrom_cons, List.flatMap_cons]
    rw [List.zipWith_append (by simp), ih]
    simp [List.zipWith_map, List.zipWith_self, jsDegrees, f, Nat.add_right_comm, ← Nat.add_assoc]

/-- The degrees of the Janson–Stefánsson tree, up to permutation, are zero for every
white vertex and one plus the original number of children for every black vertex. -/
theorem degrees_jsWhite_perm (t : PlaneTree α) :
    t.jsWhite.degrees.Perm (t.vertices.map fun u ↦
      if u.length % 2 = 0 then 0 else t.degreeAt u + 1) := by
  suffices t.jsWhite.degrees.Perm (jsDegrees t 0) by simpa [jsDegrees] using this
  induction t using jsWhite_induction_on with
  | nil => simp [jsDegrees_node]
  | cons a b ws bs hw hb =>
    simp only [jsWhite_node_cons, label_node, children_node, degrees_node,
      PlaneForest.degrees_eq_flatMap, List.flatMap_append,
      List.flatMap_map, List.flatMap_singleton, List.length_append, List.length_map,
      List.length_singleton]
    refine ((List.Perm.flatMap_left ws hw |>.append hb).cons _).trans ?_
    have htwo (w : PlaneTree α) : jsDegrees w 2 = jsDegrees w 0 := by
      simp [jsDegrees, Nat.add_mod_right]
    simpa [jsDegrees_node, htwo] using
      (List.perm_middle (a := 0) (l₁ := (ws.length + 1) :: ws.flatMap fun w ↦ jsDegrees w 0)
        (l₂ := bs.flatMap fun b ↦ jsDegrees b 1))

/-- The leaves of the transformed tree are as numerous as the even-depth vertices. -/
@[simp, simp↓] theorem count_zero_degrees_jsWhite (t : PlaneTree α) :
    t.jsWhite.degrees.count 0 = (t.vertices.filter fun u ↦ u.length % 2 = 0).length := by
  rw [t.degrees_jsWhite_perm.count_eq, List.count_eq_countP, List.countP_map,
    ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro u _
  simp

/-- Vertices with `k + 1` children correspond in number to odd-depth vertices with
`k` children in the original tree. -/
@[simp, simp↓] theorem count_succ_degrees_jsWhite (t : PlaneTree α) (k : ℕ) :
    t.jsWhite.degrees.count (k + 1) =
      ((t.vertices.filter fun u ↦ u.length % 2 = 1).map t.degreeAt).count k := by
  rw [t.degrees_jsWhite_perm.count_eq]
  simp only [List.count_eq_countP, List.countP_map, List.countP_filter]
  apply List.countP_congr
  intro u _
  simp only [Function.comp_apply, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  split <;> omega

/-! ### Examples -/

/-- The two-edge path rooted at an end becomes a root with two leaves. -/
example (a b c : α) : (node a [node b [leaf c]]).jsWhite = node b [leaf c, leaf a] := by
  simp

/-- Two black leaves form a chain with the original white root at its tip. -/
example (a b c : α) : (node a [leaf b, leaf c]).jsWhite = node b [node c [leaf a]] := by
  simp

/-- A white grandchild of the second black child precedes the chain's terminal leaf. -/
example (a b c d : α) :
    (node a [leaf b, node c [leaf d]]).jsWhite = node b [node c [leaf d, leaf a]] := by
  simp

end PlaneTree

end TauCeti
