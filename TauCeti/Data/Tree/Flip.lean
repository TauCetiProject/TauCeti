/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Tree.Parent
public import Mathlib.Data.Finset.SymmDiff
import TauCeti.Data.Finset.Basic

/-!
# Flips of binary trees

The *flip* of a labeled binary tree at a label `a` exchanges the left and the right subtree of the
vertex labeled `a`. Two trees are *flip equivalent* if a finite sequence of flips leads from one to
the other. Flips forget which child of a vertex is the left one and which is the right one, and
nothing else: two trees with distinct labels are flip equivalent exactly when they have the same
labels and the same pairs of a parent and a child.

Flips at different labels commute, and a flip undoes itself, so a sequence of flips amounts to one
simultaneous flip at a finite set of labels. This is the operation defined here.

## Main definitions

* `BinaryTree.flip S t`: the tree `t` with the two subtrees exchanged at each vertex whose label
  lies in the finite set `S`. The flip at one label `a` is `BinaryTree.flip {a} t`.
* `BinaryTree.FlipEquiv s t`: the trees `s` and `t` are flip equivalent.
* `BinaryTree.flipSetoid α`: flip equivalence as a setoid.

## Main results

* `BinaryTree.flip_flip`: flipping at `S` and then at `T` is flipping at their symmetric difference.
* `BinaryTree.flipEquiv_node_iff`: flip equivalence of two trees in terms of their subtrees.
* `BinaryTree.flipEquiv_iff_reflTransGen`: two trees are flip equivalent exactly when a finite
  sequence of flips at single labels leads from one to the other.
* `BinaryTree.flipEquiv_iff`: a tree with distinct labels is flip equivalent to another tree exactly
  when both have the same labels and the same pairs of a parent and a child.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.2, pp. 56–57.
* The definitions follow `flipAt` in `EnumerativeCombinatorics/Definitions.lean` and `FlipRel` in
  `EnumerativeCombinatorics/Permutation/FlipEquivalence.lean` of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa. The statements follow
  `flipAt_of_notMem`, `edgeTo_flipAt`, `treeEdges_flipAt`, `perm_symmOrder_flipAt`, `FlipRel.perm`,
  `FlipRel.node_left` and `FlipRel.node_right` in the second file. There a flip is at a single
  label, and trees with the same parents and children are compared through a canonical form; here
  they are compared directly.
-/

public section

open scoped symmDiff

namespace BinaryTree

variable {α β : Type*} [DecidableEq α]

/-! ### Flips -/

/-- The **flip** of a binary tree at a finite set `S` of labels: the left and the right subtree are
exchanged at every vertex whose label lies in `S`. -/
protected def flip (S : Finset α) : BinaryTree α → BinaryTree α
  | nil => nil
  | node a l r => if a ∈ S then node a (r.flip S) (l.flip S) else node a (l.flip S) (r.flip S)

variable {S T : Finset α}

@[simp]
theorem flip_nil (S : Finset α) : (nil : BinaryTree α).flip S = nil := (rfl)

/-- The flip of a node, as a single equation. -/
theorem flip_node (S : Finset α) (a : α) (l r : BinaryTree α) :
    (node a l r).flip S =
      if a ∈ S then node a (r.flip S) (l.flip S) else node a (l.flip S) (r.flip S) := (rfl)

@[simp]
theorem flip_node_of_mem {a : α} (ha : a ∈ S) (l r : BinaryTree α) :
    (node a l r).flip S = node a (r.flip S) (l.flip S) := by
  rw [flip_node, ite_eq_left ha]

@[simp]
theorem flip_node_of_notMem {a : α} (ha : a ∉ S) (l r : BinaryTree α) :
    (node a l r).flip S = node a (l.flip S) (r.flip S) := by
  rw [flip_node, ite_eq_right ha]

/-- A flip depends only on which labels of the tree lie in the set. -/
theorem flip_congr {t : BinaryTree α} (h : ∀ a ∈ t.inorder, a ∈ S ↔ a ∈ T) :
    t.flip S = t.flip T := by
  induction t with
  | nil => simp
  | node a l r hl hr => grind [flip_node, inorder_node]

@[simp]
theorem flip_empty (t : BinaryTree α) : t.flip ∅ = t := by
  induction t <;> simp_all

/-- A flip at labels that do not occur in the tree does nothing. -/
theorem flip_eq_self {t : BinaryTree α} (h : ∀ a ∈ t.inorder, a ∉ S) : t.flip S = t :=
  (flip_congr (by simpa using h)).trans (flip_empty t)

/-- **Flips compose by symmetric difference.** -/
@[simp]
theorem flip_flip (S T : Finset α) (t : BinaryTree α) : (t.flip S).flip T = t.flip (S ∆ T) := by
  induction t with
  | nil => simp
  | node a l r hl hr => by_cases hS : a ∈ S <;> by_cases hT : a ∈ T <;>
      simp [Finset.mem_symmDiff, hS, hT, hl, hr]

@[simp]
theorem root?_flip (S : Finset α) (t : BinaryTree α) : (t.flip S).root? = t.root? := by
  cases t with
  | nil => simp
  | node a l r => rw [flip_node]; split_ifs <;> simp

@[simp]
theorem flip_eq_nil_iff {t : BinaryTree α} : t.flip S = nil ↔ t = nil := by
  rw [← root?_eq_none_iff, root?_flip, root?_eq_none_iff]

/-- A flip does not change which vertices are the children of which. -/
@[simp]
theorem isParent_flip {t : BinaryTree α} {a b : α} :
    (t.flip S).IsParent a b ↔ t.IsParent a b := by
  induction t with
  | nil => simp
  | node c l r hl hr =>
    rw [flip_node]
    split_ifs <;> simp only [isParent_node, root?_flip, hl, hr]
    tauto

/-- A flip rearranges the labels of a tree. -/
theorem perm_inorder_flip (S : Finset α) (t : BinaryTree α) :
    (t.flip S).inorder.Perm t.inorder := by
  induction t with
  | nil => simp
  | node a l r hl hr =>
    rw [flip_node]
    split_ifs <;> simp only [inorder_node]
    · exact (hr.append_cons a hl).trans (List.perm_append_comm.trans List.perm_middle.symm)
    · exact hl.append_cons a hr

@[simp]
theorem perm_inorder_flip_iff {t : BinaryTree α} {l : List α} :
    (t.flip S).inorder.Perm l ↔ t.inorder.Perm l :=
  (perm_inorder_flip S t).congr_left l

@[simp]
theorem mem_inorder_flip {t : BinaryTree α} {a : α} : a ∈ (t.flip S).inorder ↔ a ∈ t.inorder :=
  (perm_inorder_flip S t).mem_iff

@[simp]
theorem nodup_inorder_flip {t : BinaryTree α} : (t.flip S).inorder.Nodup ↔ t.inorder.Nodup :=
  (perm_inorder_flip S t).nodup_iff

@[simp]
theorem numNodes_flip (S : Finset α) (t : BinaryTree α) : (t.flip S).numNodes = t.numNodes := by
  simpa using (perm_inorder_flip S t).length_eq

/-- Relabeling along `f` turns a flip at `S` into a flip at `T`, if `T` contains the new label `f a`
of a label `a` of the tree exactly when `S` contains `a`. For injective `f` this applies to the
image `T = S.image f`. -/
theorem flip_map [DecidableEq β] {f : α → β} {T : Finset β} {t : BinaryTree α}
    (h : ∀ a ∈ t.inorder, f a ∈ T ↔ a ∈ S) : (t.map f).flip T = (t.flip S).map f := by
  induction t with
  | nil => simp [map]
  | node a l r hl hr =>
    have ha := h a (by simp)
    have hl := hl fun b hb ↦ h b (by simp [hb])
    have hr := hr fun b hb ↦ h b (by simp [hb])
    by_cases haS : a ∈ S <;> simp [map, ha, haS, hl, hr]

/-! ### Flip equivalence -/

/-- Two binary trees are **flip equivalent** if one is obtained from the other by exchanging the two
subtrees at the vertices with labels in some finite set. By
`BinaryTree.flipEquiv_iff_reflTransGen`, this means that a finite sequence of flips at single labels
leads from one to the other. -/
def FlipEquiv (s t : BinaryTree α) : Prop :=
  ∃ S : Finset α, s.flip S = t

theorem flipEquiv_def {s t : BinaryTree α} : s.FlipEquiv t ↔ ∃ S : Finset α, s.flip S = t := Iff.rfl

/-- A tree is flip equivalent to each of its flips. -/
@[simp]
theorem flipEquiv_flip (S : Finset α) (t : BinaryTree α) : t.FlipEquiv (t.flip S) := ⟨S, rfl⟩

namespace FlipEquiv

variable {s t u : BinaryTree α}

@[refl, simp]
protected theorem refl (t : BinaryTree α) : t.FlipEquiv t := ⟨∅, flip_empty t⟩

@[symm]
protected theorem symm (h : s.FlipEquiv t) : t.FlipEquiv s := by
  obtain ⟨S, rfl⟩ := h
  exact ⟨S, by simp⟩

@[trans]
protected theorem trans (h : s.FlipEquiv t) (h' : t.FlipEquiv u) : s.FlipEquiv u := by
  obtain ⟨S, rfl⟩ := h
  obtain ⟨T, rfl⟩ := h'
  exact ⟨S ∆ T, (flip_flip S T s).symm⟩

/-- Flip equivalent trees have the same root. -/
theorem root?_eq (h : s.FlipEquiv t) : s.root? = t.root? := by
  obtain ⟨S, rfl⟩ := h
  exact (root?_flip S s).symm

/-- Flip equivalent trees have the same pairs of a parent and a child. -/
theorem isParent_iff (h : s.FlipEquiv t) {a b : α} : s.IsParent a b ↔ t.IsParent a b := by
  obtain ⟨S, rfl⟩ := h
  exact isParent_flip.symm

/-- Flip equivalent trees have the same labels. -/
theorem perm_inorder (h : s.FlipEquiv t) : s.inorder.Perm t.inorder := by
  obtain ⟨S, rfl⟩ := h
  exact (perm_inorder_flip S s).symm

/-- Relabeling flip equivalent trees along a map that is injective on their labels gives flip
equivalent trees. -/
protected theorem map [DecidableEq β] {f : α → β} (hf : Set.InjOn f {a | a ∈ s.inorder})
    (h : s.FlipEquiv t) : (s.map f).FlipEquiv (t.map f) := by
  obtain ⟨S, rfl⟩ := h
  refine ⟨(S.filter (· ∈ s.inorder)).image f, flip_map fun a ha ↦ ?_⟩
  simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨b, ⟨hbS, hb⟩, hba⟩ ↦ hf hb ha hba ▸ hbS, fun haS ↦ ⟨a, ⟨haS, ha⟩, rfl⟩⟩

/-- The subtrees of `node a l r` may be replaced by flip equivalent ones, if `l` and `r` have no
common label and `a` is not among their labels. Otherwise this can fail, because a flip acts on
every vertex with a given label. -/
protected theorem node {a : α} {l l' r r' : BinaryTree α} (hal : a ∉ l.inorder)
    (har : a ∉ r.inorder) (hlr : l.inorder.Disjoint r.inorder) (hl : l.FlipEquiv l')
    (hr : r.FlipEquiv r') : (node a l r).FlipEquiv (node a l' r') := by
  obtain ⟨S, rfl⟩ := hl
  obtain ⟨T, rfl⟩ := hr
  refine ⟨S.filter (· ∈ l.inorder) ∪ T.filter (· ∈ r.inorder), ?_⟩
  rw [flip_node_of_notMem (by simp [hal, har])]
  congr 1 <;> refine flip_congr fun b hb ↦ ?_
  · have := hlr hb
    simp_all
  · have := hlr.symm hb
    simp_all

/-- The two subtrees of `node a l r` may be exchanged if `a` is not among their labels. -/
theorem node_swap {a : α} {l r : BinaryTree α} (hal : a ∉ l.inorder) (har : a ∉ r.inorder) :
    (node a l r).FlipEquiv (node a r l) := by
  refine ⟨{a}, ?_⟩
  rw [flip_node_of_mem (Finset.mem_singleton_self a)]
  congr 1 <;> exact flip_eq_self (by grind)

/-- Flip equivalent trees have the same root label, and their subtrees are flip equivalent in one of
the two orders. -/
theorem of_node {a b : α} {l l' r r' : BinaryTree α} (h : (node a l r).FlipEquiv (node b l' r')) :
    a = b ∧ (l.FlipEquiv l' ∧ r.FlipEquiv r' ∨ l.FlipEquiv r' ∧ r.FlipEquiv l') := by
  obtain ⟨S, hS⟩ := h
  rw [flip_node] at hS
  split_ifs at hS <;> obtain ⟨rfl, rfl, rfl⟩ := node.inj hS <;> simp

/-- Flip equivalence is an equivalence relation. -/
protected theorem equivalence : Equivalence (FlipEquiv (α := α)) :=
  ⟨.refl, .symm, .trans⟩

end FlipEquiv

variable (α) in
/-- Flip equivalence as a setoid on the binary trees with labels in `α`. -/
def flipSetoid : Setoid (BinaryTree α) := ⟨FlipEquiv, FlipEquiv.equivalence⟩

@[simp]
theorem flipSetoid_apply {s t : BinaryTree α} : flipSetoid α s t ↔ s.FlipEquiv t := Iff.rfl

/-- Only the empty tree is flip equivalent to the empty tree. -/
@[simp]
theorem flipEquiv_nil_iff {t : BinaryTree α} : t.FlipEquiv nil ↔ t = nil := by
  simp [flipEquiv_def]

/-- Only the empty tree is flip equivalent to the empty tree. -/
@[simp]
theorem nil_flipEquiv_iff {t : BinaryTree α} : (nil : BinaryTree α).FlipEquiv t ↔ t = nil := by
  simp [flipEquiv_def, eq_comm]

/-- If `l` and `r` have no common label and `a` is not among their labels, then `node a l r` is flip
equivalent to `node b l' r'` exactly when `a = b` and the subtrees are flip equivalent in one of the
two orders. -/
theorem flipEquiv_node_iff {a b : α} {l l' r r' : BinaryTree α} (hal : a ∉ l.inorder)
    (har : a ∉ r.inorder) (hlr : l.inorder.Disjoint r.inorder) :
    (node a l r).FlipEquiv (node b l' r') ↔
      a = b ∧ (l.FlipEquiv l' ∧ r.FlipEquiv r' ∨ l.FlipEquiv r' ∧ r.FlipEquiv l') := by
  refine ⟨FlipEquiv.of_node, ?_⟩
  rintro ⟨rfl, ⟨hl, hr⟩ | ⟨hl, hr⟩⟩
  · exact .node hal har hlr hl hr
  · exact (FlipEquiv.node_swap hal har).trans (.node har hal hlr.symm hr hl)

/-- **Flip equivalence through sequences of flips**: two trees are flip equivalent exactly when a
finite sequence of flips at single labels leads from one to the other. -/
theorem flipEquiv_iff_reflTransGen {s t : BinaryTree α} :
    s.FlipEquiv t ↔ Relation.ReflTransGen (fun s t ↦ ∃ a : α, s.flip {a} = t) s t := by
  constructor
  · rintro ⟨S, rfl⟩
    induction S using Finset.induction_on with
    | empty => rw [flip_empty]
    | insert a S ha ih =>
      exact ih.tail ⟨a, by rw [flip_flip, Finset.symmDiff_singleton, ite_eq_right ha]⟩
  · refine Relation.reflTransGen_le_of_equivalence_of_le FlipEquiv.equivalence ?_ s t
    rintro s _ ⟨a, rfl⟩
    exact flipEquiv_flip {a} s

omit [DecidableEq α] in
/-- If the children of every vertex of `node a l r` are described by the relation `E`, then so are
the children of every vertex of `l` and `r`. -/
private theorem forall_isParent_iff_of_node {E : α → α → Prop} {a : α} {l r : BinaryTree α}
    (h : (node a l r).inorder.Nodup)
    (hE : ∀ c ∈ (node a l r).inorder, ∀ b, (node a l r).IsParent c b ↔ E c b) :
    (∀ c ∈ l.inorder, ∀ b, l.IsParent c b ↔ E c b) ∧
      ∀ c ∈ r.inorder, ∀ b, r.IsParent c b ↔ E c b := by
  obtain ⟨-, -, hal, har, hlr⟩ := nodup_inorder_node_iff.1 h
  refine ⟨fun c hc b ↦ ?_, fun c hc b ↦ ?_⟩ <;> rw [← hE c (by simp [hc])]
  · exact (isParent_node_of_notMem_right (ne_of_mem_of_not_mem hc hal) (hlr hc)).symm
  · exact (isParent_node_of_notMem_left (ne_of_mem_of_not_mem hc har) (hlr.symm hc)).symm

/-- Two trees with distinct labels and the same root are flip equivalent if in both of them the
children of every vertex are described by the same relation `E`. -/
private theorem flipEquiv_of_forall_isParent_iff (E : α → α → Prop) {s t : BinaryTree α}
    (hs : s.inorder.Nodup) (ht : t.inorder.Nodup) (hroot : s.root? = t.root?)
    (hsE : ∀ a ∈ s.inorder, ∀ b, s.IsParent a b ↔ E a b)
    (htE : ∀ a ∈ t.inorder, ∀ b, t.IsParent a b ↔ E a b) : s.FlipEquiv t := by
  induction s generalizing t with
  | nil => rw [root?_nil, eq_comm, root?_eq_none_iff] at hroot; rw [hroot]
  | node a l r ihl ihr =>
    cases t with
    | nil => simp at hroot
    | node a' l' r' =>
      obtain rfl : a = a' := by simpa using hroot
      obtain ⟨hl, hr, hal, har, hlr⟩ := nodup_inorder_node_iff.1 hs
      obtain ⟨hl', hr', hal', har', hlr'⟩ := nodup_inorder_node_iff.1 ht
      -- The two trees have the same children of the root.
      have hchild b :
          l.root? = some b ∨ r.root? = some b ↔ l'.root? = some b ∨ r'.root? = some b := by
        rw [← isParent_node_self hal har, ← isParent_node_self hal' har', hsE a (by simp),
          htE a (by simp)]
      have hne {l r : BinaryTree α} (h : l.inorder.Disjoint r.inorder) b (hb : l.root? = some b) :
          r.root? ≠ some b := fun hb' ↦
        h (mem_inorder_of_root?_eq_some hb) (mem_inorder_of_root?_eq_some hb')
      have hroots : (l.root? = l'.root? ∧ r.root? = r'.root?) ∨
          (l.root? = r'.root? ∧ r.root? = l'.root?) := by
        cases hx : l.root? <;> cases hy : r.root? <;> cases hx' : l'.root? <;>
          cases hy' : r'.root? <;> grind [hne hlr, hne hlr']
      obtain ⟨hlE, hrE⟩ := forall_isParent_iff_of_node hs hsE
      obtain ⟨hlE', hrE'⟩ := forall_isParent_iff_of_node ht htE
      exact (flipEquiv_node_iff hal har hlr).2 ⟨rfl, hroots.imp
        (fun ⟨hxl, hxr⟩ ↦ ⟨ihl hl hl' hxl hlE hlE', ihr hr hr' hxr hrE hrE'⟩)
        fun ⟨hxl, hxr⟩ ↦ ⟨ihl hl hr' hxl hlE hrE', ihr hr hl' hxr hrE hlE'⟩⟩

/-- **Flips forget left and right, and nothing else**: a tree with distinct labels is flip
equivalent to another tree exactly when both have the same labels and the same pairs of a parent and
a child. -/
theorem flipEquiv_iff {s t : BinaryTree α} (hs : s.inorder.Nodup) :
    s.FlipEquiv t ↔ s.inorder.Perm t.inorder ∧ ∀ a b, s.IsParent a b ↔ t.IsParent a b := by
  refine ⟨fun h ↦ ⟨h.perm_inorder, fun _ _ ↦ h.isParent_iff⟩, fun ⟨hperm, h⟩ ↦ ?_⟩
  have ht := hperm.nodup_iff.1 hs
  refine flipEquiv_of_forall_isParent_iff t.IsParent hs ht ?_ (fun a _ ↦ h a) fun _ _ _ ↦ Iff.rfl
  ext a
  simp only [root?_eq_some_iff_forall_not_isParent, hs, ht, hperm.mem_iff, h]

end BinaryTree
