/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import TauCeti.Combinatorics.Tree.Plane.Labelling.Basic
import TauCeti.Combinatorics.Tree.Plane.Enumeration

/-!
# Removing the first child of the root of a labelled plane tree

Let the root of a plane tree have a first child, with subtree `s`, and let `r` be the tree that
remains when `s` is removed. A labelling of the whole tree is the same as three independent choices:
the label `δ ∈ {-1, 0, 1}` of the first child, a labelling of `s`, whose labels are those of the
whole tree minus `δ`, and a labelling of `r`, whose labels are those of the whole tree.

The labels of the whole tree are therefore the labels of `s` raised by `δ` and the labels of `r`, so
the labellings all of whose labels satisfy a condition can be counted by recursion on the number of
edges. This is used to count the labelled trees whose labels are all positive when the root is given
the label `i`.

## Main definitions

* `TauCeti.PlaneTree.labellingNodeConsEquiv`: the labellings of a tree whose root has a first child,
  as triples of the label of this child and labellings of the two parts of the tree.

## Main statements

* `TauCeti.PlaneTree.forall_vertices_labellingNodeConsEquiv_iff`: a condition on all the labels of
  the tree, in terms of the triple.
* `TauCeti.PlaneTree.natCard_labelling_forall_node_cons`: the number of labellings of a fixed tree
  whose labels all satisfy a condition.
* `TauCeti.natCard_labelledTree_forall_succ`: the number of labelled trees with `n + 1` edges whose
  labels all satisfy a condition.
-/

public section

open Finset

namespace TauCeti

namespace PlaneTree

variable {α : Type*}

/-- The labels of the subtree `s` of the first child, read in the whole tree and lowered by the
label of the first child, and `0` off the vertices of `s`. -/
private def firstChildLabels (s : PlaneTree α) (ℓ : List ℕ → ℤ) (u : List ℕ) : ℤ :=
  if u ∈ s.vertices then ℓ (1 :: u) - ℓ [1] else 0

/-- The labels that remain when the first child is removed: the other children are renumbered. -/
private def eraseFirstChildLabels (ℓ : List ℕ → ℤ) : List ℕ → ℤ
  | (j + 1) :: u => ℓ ((j + 2) :: u)
  | u => ℓ u

/-- The labels of the tree obtained by attaching `s` as a new first child of label `δ`, when `s` has
the labels `ℓ₁` and the other tree has the labels `ℓ₂`. -/
private def consLabels (s : PlaneTree α) (δ : ℤ) (ℓ₁ ℓ₂ : List ℕ → ℤ) : List ℕ → ℤ
  | 1 :: u => if u ∈ s.vertices then δ + ℓ₁ u else 0
  | (j + 2) :: u => ℓ₂ ((j + 1) :: u)
  | u => ℓ₂ u

variable {a : α} {s : PlaneTree α} {ts : PlaneForest α} {ℓ ℓ₁ ℓ₂ : List ℕ → ℤ} {δ : ℤ}

private theorem isLabelling_firstChildLabels (h : (node a (s :: ts)).IsLabelling ℓ) :
    s.IsLabelling (firstChildLabels s ℓ) := by
  refine (isLabelling_def _ _).2 ⟨by simp [firstChildLabels], fun u hu j hj ↦ ?_,
    fun u hu ↦ by simp [firstChildLabels, hu]⟩
  have := h.abs_sub_le_one (u := 1 :: u) (one_cons_mem_vertices_node_cons.2 hj)
  simpa [firstChildLabels, hu, hj] using this

private theorem isLabelling_eraseFirstChildLabels (h : (node a (s :: ts)).IsLabelling ℓ) :
    (node a ts).IsLabelling (eraseFirstChildLabels ℓ) := by
  refine (isLabelling_def _ _).2 ⟨by simpa [eraseFirstChildLabels] using h.apply_nil,
    fun u hu j hj ↦ ?_, fun u hu ↦ ?_⟩
  · match u, j with
    | [], 0 => exact absurd hj (zero_cons_notMem_vertices _ _)
    | [], j + 1 =>
      simpa [eraseFirstChildLabels] using
        h.abs_sub_le_one (u := []) (add_two_cons_mem_vertices_node_cons.2 hj)
    | 0 :: u, _ => exact absurd hu (zero_cons_notMem_vertices _ _)
    | (k + 1) :: u, j =>
      simpa [eraseFirstChildLabels] using
        h.abs_sub_le_one (u := (k + 2) :: u) (add_two_cons_mem_vertices_node_cons.2 hj)
  · match u with
    | [] => exact absurd (nil_mem_vertices _) hu
    | 0 :: u =>
      simpa [eraseFirstChildLabels] using
        h.apply_eq_zero_of_notMem (zero_cons_notMem_vertices _ u)
    | (k + 1) :: u =>
      simpa [eraseFirstChildLabels] using
        h.apply_eq_zero_of_notMem (mt add_two_cons_mem_vertices_node_cons.1 hu)

private theorem isLabelling_consLabels (hδ : |δ| ≤ 1) (h₁ : s.IsLabelling ℓ₁)
    (h₂ : (node a ts).IsLabelling ℓ₂) : (node a (s :: ts)).IsLabelling (consLabels s δ ℓ₁ ℓ₂) := by
  refine (isLabelling_def _ _).2 ⟨by simpa [consLabels] using h₂.apply_nil,
    fun u hu j hj ↦ ?_, fun u hu ↦ ?_⟩
  · match u, j with
    | [], 0 => exact absurd hj (zero_cons_notMem_vertices _ _)
    | [], 1 => simpa [consLabels, h₁.apply_nil, h₂.apply_nil] using hδ
    | [], j + 2 =>
      simpa [consLabels] using
        h₂.abs_sub_le_one (u := []) (add_two_cons_mem_vertices_node_cons.1 hj)
    | 0 :: u, _ => exact absurd hu (zero_cons_notMem_vertices _ _)
    | 1 :: u, j =>
      have hu' := one_cons_mem_vertices_node_cons.1 hu
      have hj' : u ++ [j] ∈ s.vertices := one_cons_mem_vertices_node_cons.1 hj
      simpa [consLabels, hu', hj'] using h₁.abs_sub_le_one hj'
    | (k + 2) :: u, j =>
      simpa [consLabels] using
        h₂.abs_sub_le_one (u := (k + 1) :: u) (add_two_cons_mem_vertices_node_cons.1 hj)
  · match u with
    | [] => exact absurd (nil_mem_vertices _) hu
    | 0 :: u =>
      simpa [consLabels] using h₂.apply_eq_zero_of_notMem (zero_cons_notMem_vertices _ u)
    | 1 :: u => simp [consLabels, mt one_cons_mem_vertices_node_cons.2 hu]
    | (k + 2) :: u =>
      simpa [consLabels] using
        h₂.apply_eq_zero_of_notMem (mt add_two_cons_mem_vertices_node_cons.2 hu)

variable (a s ts)

/-- A labelling of the tree `node a (s :: ts)` is the same as the label in `{-1, 0, 1}` of the first
child of the root, a labelling of the subtree `s` of this child and a labelling of the tree
`node a ts` without this child. The labels of `s` are lowered by the label of its root; the other
labels do not change. -/
def labellingNodeConsEquiv :
    {ℓ : List ℕ → ℤ // (node a (s :: ts)).IsLabelling ℓ} ≃
      {δ : ℤ // |δ| ≤ 1} × {ℓ : List ℕ → ℤ // s.IsLabelling ℓ} ×
        {ℓ : List ℕ → ℤ // (node a ts).IsLabelling ℓ} where
  toFun ℓ :=
    ⟨⟨ℓ.val [1], by
        simpa [ℓ.property.apply_nil] using ℓ.property.abs_sub_le_one (u := []) (j := 1)
          (one_cons_mem_vertices_node_cons.2 s.nil_mem_vertices)⟩,
      ⟨_, isLabelling_firstChildLabels ℓ.property⟩,
      ⟨_, isLabelling_eraseFirstChildLabels ℓ.property⟩⟩
  invFun x := ⟨_, isLabelling_consLabels x.1.property x.2.1.property x.2.2.property⟩
  left_inv ℓ := by
    ext u
    match u with
    | [] => simp [consLabels, eraseFirstChildLabels]
    | 0 :: u => simp [consLabels, eraseFirstChildLabels]
    | 1 :: u =>
      by_cases hu : u ∈ s.vertices
      · simp [consLabels, firstChildLabels, hu]
      · simpa [consLabels, hu] using
          (ℓ.property.apply_eq_zero_of_notMem (mt one_cons_mem_vertices_node_cons.1 hu)).symm
    | (k + 2) :: u => simp [consLabels, eraseFirstChildLabels]
  right_inv x := by
    obtain ⟨⟨δ, hδ⟩, ⟨ℓ₁, h₁⟩, ⟨ℓ₂, h₂⟩⟩ := x
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · simp [consLabels, h₁.apply_nil]
    · ext u
      by_cases hu : u ∈ s.vertices
      · simp [consLabels, firstChildLabels, hu, h₁.apply_nil]
      · simp [firstChildLabels, hu, h₁.apply_eq_zero_of_notMem hu]
    · ext u
      match u with
      | [] => simp [consLabels, eraseFirstChildLabels]
      | 0 :: u => simp [consLabels, eraseFirstChildLabels]
      | (k + 1) :: u => simp [consLabels, eraseFirstChildLabels]

variable {a s ts}

/-- The first component of the triple is the label of the first child of the root. -/
@[simp] theorem labellingNodeConsEquiv_apply_fst_coe
    (ℓ : {ℓ : List ℕ → ℤ // (node a (s :: ts)).IsLabelling ℓ}) :
    ((labellingNodeConsEquiv a s ts ℓ).1 : ℤ) = ℓ.val [1] :=
  (rfl)

/-- At a vertex `u` of the subtree of the first child, the second component of the triple is the
label of this vertex in the whole tree minus the label of the first child. -/
@[simp] theorem labellingNodeConsEquiv_apply_snd_fst_coe_of_mem
    (ℓ : {ℓ : List ℕ → ℤ // (node a (s :: ts)).IsLabelling ℓ}) {u : List ℕ} (hu : u ∈ s.vertices) :
    (labellingNodeConsEquiv a s ts ℓ).2.1.val u = ℓ.val (1 :: u) - ℓ.val [1] := by
  simp [labellingNodeConsEquiv, firstChildLabels, hu]

/-- Off the vertices of the subtree of the first child, the second component of the triple is
`0`. -/
@[simp] theorem labellingNodeConsEquiv_apply_snd_fst_coe_of_notMem
    (ℓ : {ℓ : List ℕ → ℤ // (node a (s :: ts)).IsLabelling ℓ}) {u : List ℕ} (hu : u ∉ s.vertices) :
    (labellingNodeConsEquiv a s ts ℓ).2.1.val u = 0 :=
  (labellingNodeConsEquiv a s ts ℓ).2.1.property.apply_eq_zero_of_notMem hu

/-- The root of the tree without the first child has label `0`. -/
@[simp] theorem labellingNodeConsEquiv_apply_snd_snd_coe_nil
    (ℓ : {ℓ : List ℕ → ℤ // (node a (s :: ts)).IsLabelling ℓ}) :
    (labellingNodeConsEquiv a s ts ℓ).2.2.val [] = 0 :=
  (labellingNodeConsEquiv a s ts ℓ).2.2.property.apply_nil

/-- The addresses starting with `0` are not vertices, so the third component of the triple is `0`
there. -/
@[simp] theorem labellingNodeConsEquiv_apply_snd_snd_coe_zero_cons
    (ℓ : {ℓ : List ℕ → ℤ // (node a (s :: ts)).IsLabelling ℓ}) (u : List ℕ) :
    (labellingNodeConsEquiv a s ts ℓ).2.2.val (0 :: u) = 0 :=
  (labellingNodeConsEquiv a s ts ℓ).2.2.property.apply_eq_zero_of_notMem
    (zero_cons_notMem_vertices _ u)

/-- At a vertex outside the subtree of the first child, other than the root, the third component of
the triple is the label of this vertex in the whole tree, where the number of the child of the root
above it is larger by one. -/
@[simp] theorem labellingNodeConsEquiv_apply_snd_snd_coe_succ_cons
    (ℓ : {ℓ : List ℕ → ℤ // (node a (s :: ts)).IsLabelling ℓ}) (j : ℕ) (u : List ℕ) :
    (labellingNodeConsEquiv a s ts ℓ).2.2.val ((j + 1) :: u) = ℓ.val ((j + 2) :: u) := by
  simp [labellingNodeConsEquiv, eraseFirstChildLabels]

/-- In the labelling given by a triple, the root has label `0`. -/
@[simp] theorem labellingNodeConsEquiv_symm_apply_coe_nil
    (x : {δ : ℤ // |δ| ≤ 1} × {ℓ : List ℕ → ℤ // s.IsLabelling ℓ} ×
      {ℓ : List ℕ → ℤ // (node a ts).IsLabelling ℓ}) :
    ((labellingNodeConsEquiv a s ts).symm x).val [] = 0 :=
  ((labellingNodeConsEquiv a s ts).symm x).property.apply_nil

/-- The addresses starting with `0` are not vertices, so the labelling given by a triple is `0`
there. -/
@[simp] theorem labellingNodeConsEquiv_symm_apply_coe_zero_cons
    (x : {δ : ℤ // |δ| ≤ 1} × {ℓ : List ℕ → ℤ // s.IsLabelling ℓ} ×
      {ℓ : List ℕ → ℤ // (node a ts).IsLabelling ℓ}) (u : List ℕ) :
    ((labellingNodeConsEquiv a s ts).symm x).val (0 :: u) = 0 :=
  ((labellingNodeConsEquiv a s ts).symm x).property.apply_eq_zero_of_notMem
    (zero_cons_notMem_vertices _ u)

/-- In the labelling given by a triple, the first child of the root has the first component of the
triple as its label. The priority puts this before the lemma on all the vertices `1 :: u`. -/
@[simp high] theorem labellingNodeConsEquiv_symm_apply_coe_singleton_one
    (x : {δ : ℤ // |δ| ≤ 1} × {ℓ : List ℕ → ℤ // s.IsLabelling ℓ} ×
      {ℓ : List ℕ → ℤ // (node a ts).IsLabelling ℓ}) :
    ((labellingNodeConsEquiv a s ts).symm x).val [1] = x.1 := by
  rw [← labellingNodeConsEquiv_apply_fst_coe, Equiv.apply_symm_apply]

/-- At a vertex `1 :: u` of the subtree of the first child, the labelling given by a triple is the
label of the first child plus the label of `u` in this subtree. -/
@[simp] theorem labellingNodeConsEquiv_symm_apply_coe_one_cons_of_mem
    (x : {δ : ℤ // |δ| ≤ 1} × {ℓ : List ℕ → ℤ // s.IsLabelling ℓ} ×
      {ℓ : List ℕ → ℤ // (node a ts).IsLabelling ℓ}) {u : List ℕ} (hu : u ∈ s.vertices) :
    ((labellingNodeConsEquiv a s ts).symm x).val (1 :: u) = x.1 + x.2.1.val u := by
  simp [labellingNodeConsEquiv, consLabels, hu]

/-- If `u` is not a vertex of the subtree of the first child, then the labelling given by a triple
is `0` at `1 :: u`. -/
@[simp] theorem labellingNodeConsEquiv_symm_apply_coe_one_cons_of_notMem
    (x : {δ : ℤ // |δ| ≤ 1} × {ℓ : List ℕ → ℤ // s.IsLabelling ℓ} ×
      {ℓ : List ℕ → ℤ // (node a ts).IsLabelling ℓ}) {u : List ℕ} (hu : u ∉ s.vertices) :
    ((labellingNodeConsEquiv a s ts).symm x).val (1 :: u) = 0 :=
  ((labellingNodeConsEquiv a s ts).symm x).property.apply_eq_zero_of_notMem
    (mt one_cons_mem_vertices_node_cons.1 hu)

/-- At a vertex `(j + 2) :: u`, outside the subtree of the first child, the labelling given by a
triple is the label of the vertex `(j + 1) :: u` of the tree without this subtree. -/
@[simp] theorem labellingNodeConsEquiv_symm_apply_coe_add_two_cons
    (x : {δ : ℤ // |δ| ≤ 1} × {ℓ : List ℕ → ℤ // s.IsLabelling ℓ} ×
      {ℓ : List ℕ → ℤ // (node a ts).IsLabelling ℓ}) (j : ℕ) (u : List ℕ) :
    ((labellingNodeConsEquiv a s ts).symm x).val ((j + 2) :: u) = x.2.2.val ((j + 1) :: u) := by
  simp [labellingNodeConsEquiv, consLabels]

/-- All labels of a tree whose root has a first child satisfy `P` iff all labels of the subtree of
this child satisfy `P` once they are raised by the label of the child, and all labels of the tree
without this subtree satisfy `P`. -/
theorem forall_vertices_labellingNodeConsEquiv_iff (P : ℤ → Prop)
    (ℓ : {ℓ : List ℕ → ℤ // (node a (s :: ts)).IsLabelling ℓ}) :
    (∀ u ∈ (node a (s :: ts)).vertices, P (ℓ.val u)) ↔
      (∀ u ∈ s.vertices,
        P ((labellingNodeConsEquiv a s ts ℓ).1 + (labellingNodeConsEquiv a s ts ℓ).2.1.val u)) ∧
      ∀ u ∈ (node a ts).vertices, P ((labellingNodeConsEquiv a s ts ℓ).2.2.val u) := by
  refine ⟨fun h ↦ ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩, fun h u hu ↦ ?_⟩
  · simpa [hu] using h (1 :: u) (one_cons_mem_vertices_node_cons.2 hu)
  · match u with
    | [] => simpa [ℓ.property.apply_nil] using h [] (nil_mem_vertices _)
    | 0 :: u => exact absurd hu (zero_cons_notMem_vertices _ _)
    | (k + 1) :: u => simpa using h ((k + 2) :: u) (add_two_cons_mem_vertices_node_cons.2 hu)
  · match u with
    | [] => simpa [ℓ.property.apply_nil] using h.2 [] (nil_mem_vertices _)
    | 0 :: u => exact absurd hu (zero_cons_notMem_vertices _ _)
    | 1 :: u =>
      have hu' := one_cons_mem_vertices_node_cons.1 hu
      simpa [hu'] using h.1 u hu'
    | (k + 2) :: u =>
      simpa using h.2 ((k + 1) :: u) (add_two_cons_mem_vertices_node_cons.1 hu)

variable (a s ts)

/-- The number of labellings of the tree `node a (s :: ts)` all of whose labels satisfy `P` is the
number of labellings of `node a ts` with this property, times the sum over `δ ∈ {-1, 0, 1}` of the
number of labellings of `s` all of whose labels satisfy `P` once they are raised by `δ`. -/
theorem natCard_labelling_forall_node_cons (P : ℤ → Prop) :
    Nat.card {ℓ : List ℕ → ℤ // (node a (s :: ts)).IsLabelling ℓ ∧
        ∀ u ∈ (node a (s :: ts)).vertices, P (ℓ u)} =
      (∑ δ ∈ Icc (-1) 1,
        Nat.card {ℓ : List ℕ → ℤ // s.IsLabelling ℓ ∧ ∀ u ∈ s.vertices, P (δ + ℓ u)}) *
      Nat.card {ℓ : List ℕ → ℤ // (node a ts).IsLabelling ℓ ∧
        ∀ u ∈ (node a ts).vertices, P (ℓ u)} := by
  let e : {ℓ : List ℕ → ℤ // (node a (s :: ts)).IsLabelling ℓ ∧
        ∀ u ∈ (node a (s :: ts)).vertices, P (ℓ u)} ≃
      (Σ δ : {δ : ℤ // |δ| ≤ 1},
        {ℓ : List ℕ → ℤ // s.IsLabelling ℓ ∧ ∀ u ∈ s.vertices, P (δ + ℓ u)}) ×
      {ℓ : List ℕ → ℤ // (node a ts).IsLabelling ℓ ∧ ∀ u ∈ (node a ts).vertices, P (ℓ u)} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans <|
    ((labellingNodeConsEquiv a s ts).subtypeEquiv
      (q := fun x ↦ (∀ u ∈ s.vertices, P (x.1.val + x.2.1.val u)) ∧
        ∀ u ∈ (node a ts).vertices, P (x.2.2.val u))
      (forall_vertices_labellingNodeConsEquiv_iff P)).trans
    { toFun x := ⟨⟨x.val.1, x.val.2.1.val, x.val.2.1.property, x.property.1⟩,
        ⟨x.val.2.2.val, x.val.2.2.property, x.property.2⟩⟩
      invFun y := ⟨⟨y.1.1, ⟨y.1.2.val, y.1.2.property.1⟩, ⟨y.2.val, y.2.property.1⟩⟩,
        y.1.2.property.2, y.2.property.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hmem (δ : ℤ) : δ ∈ Icc (-1) 1 ↔ |δ| ≤ 1 := by rw [mem_Icc, abs_le]
  have : Fintype {δ : ℤ // |δ| ≤ 1} := Fintype.subtype _ hmem
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_sigma, sum_subtype _ hmem]

end PlaneTree

/-- A labelled tree all of whose labels satisfy `P` is a tree with a labelling all of whose labels
satisfy `P`. -/
private def labelledTreeForallEquivSigma (n : ℕ) (P : ℤ → Prop) :
    {x : LabelledTree n // ∀ u ∈ x.val.1.vertices, P (x.val.2 u)} ≃
      Σ t : {t : PlaneTree Unit // t.size = n + 1},
        {ℓ : List ℕ → ℤ // t.val.IsLabelling ℓ ∧ ∀ u ∈ t.val.vertices, P (ℓ u)} :=
  ((labelledTreeEquivSigma n).subtypeEquiv
    (q := fun y ↦ ∀ u ∈ y.1.val.vertices, P (y.2.val u)) fun _ ↦ by simp).trans
  { toFun y := ⟨y.val.1, y.val.2.val, y.val.2.property, y.property⟩
    invFun z := ⟨⟨z.1, z.2.val, z.2.property.1⟩, z.2.property.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }

/-- The number of labelled trees with `n + 1` edges all of whose labels satisfy `P` is the sum, over
`k + l = n` and `δ ∈ {-1, 0, 1}`, of the number of labelled trees with `k` edges all of whose labels
satisfy `P` once they are raised by `δ`, times the number of labelled trees with `l` edges all of
whose labels satisfy `P`. -/
theorem natCard_labelledTree_forall_succ (n : ℕ) (P : ℤ → Prop) :
    Nat.card {x : LabelledTree (n + 1) // ∀ u ∈ x.val.1.vertices, P (x.val.2 u)} =
      ∑ p ∈ antidiagonal n,
        (∑ δ ∈ Icc (-1) 1,
          Nat.card {x : LabelledTree p.1 // ∀ u ∈ x.val.1.vertices, P (δ + x.val.2 u)}) *
        Nat.card {x : LabelledTree p.2 // ∀ u ∈ x.val.1.vertices, P (x.val.2 u)} := by
  have (k : ℕ) := Fintype.ofFinite {t : PlaneTree Unit // t.size = k}
  have key (k : ℕ) (Q : ℤ → Prop) :=
    (Nat.card_congr (labelledTreeForallEquivSigma k Q)).trans Nat.card_sigma
  rw [key, ← (PlaneTree.firstChildEquiv Unit n).symm.sum_comp, Fintype.sum_sigma,
    ← sum_coe_sort (antidiagonal n)]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [fun δ : ℤ ↦ key p.val.1 (P <| δ + ·), key]
  rw [Fintype.sum_prod_type, sum_comm (s := Icc (-1) 1), sum_mul_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun ⟨⟨a, ts⟩, hr⟩ _ ↦ ?_
  simp only [PlaneTree.firstChildEquiv_symm_apply_coe, PlaneTree.label_node,
    PlaneTree.children_node, PlaneTree.natCard_labelling_forall_node_cons]

end TauCeti
