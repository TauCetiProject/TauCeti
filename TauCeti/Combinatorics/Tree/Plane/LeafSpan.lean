/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.STree.Basic
public import Mathlib.Data.Multiset.AddSub

/-!
# The leaves spanned by the internal vertices of a plane tree

Number the leaves of a plane tree or forest `a, a + 1, …` from left to right. The leaves of the
subtree at a vertex are consecutive. If they are those with the numbers `i, …, j - 1`, the vertex
*spans* the pair `(i, j)`. This file defines the multiset of the pairs spanned by the internal
vertices and, more generally, sums over the internal vertices of a function of the spanned pair and
the number of children.

The spanned pairs do not cross, and they determine an unlabelled plane tree. For a forest the number
of leaves is needed as well, since a tree with one vertex spans nothing.

## Main definitions

* `TauCeti.PlaneTree.spanSum φ a t`, `TauCeti.PlaneForest.spanSum φ a f`: the sum over the internal
  vertices of `φ i j k`, where `(i, j)` is the pair spanned by the vertex and `k` is its number of
  children.
* `TauCeti.PlaneTree.spans a t`, `TauCeti.PlaneForest.spans a f`: the multiset of the pairs spanned
  by the internal vertices.

## Main results

* `TauCeti.PlaneTree.spanSum_eq_sum_map_degrees`: if the summand depends only on the number of
  children, the sum is a sum over the nonzero letters of the depth-first word. Special cases count
  the internal vertices (`TauCeti.PlaneTree.spanSum_one`) and characterise the plane `S`-trees
  (`TauCeti.PlaneTree.spanSum_ite_mem_eq_zero_iff`).
* `TauCeti.PlaneTree.not_lt_and_lt_and_lt_of_mem_spans`: the spanned pairs do not cross.
* `TauCeti.PlaneTree.spans_injective`: an unlabelled plane tree is determined by the pairs that its
  internal vertices span.
* `TauCeti.PlaneForest.eq_of_spans_eq`: an unlabelled plane forest is determined by its number of
  leaves and the pairs that its internal vertices span.
-/

public section

namespace TauCeti

open PlaneTree

variable {α A : Type*}

/-! ### Sums over the internal vertices -/

section Sum

variable [AddMonoid A]

mutual
/-- Let the leaves of `t` be numbered `a, a + 1, …` from left to right. This is the sum over the
internal vertices of `t`, in depth-first order, of `φ i j k`, where the leaves of the subtree at the
vertex are those from `i` to `j - 1` and `k` is its number of children. -/
def PlaneTree.spanSum (φ : ℕ → ℕ → ℕ → A) (a : ℕ) : PlaneTree α → A
  | .node _ ts => (if ts = [] then 0 else φ a (a + (ts.map leafCount).sum) ts.length) +
      PlaneForest.spanSum φ a ts
/-- The sum of `TauCeti.PlaneTree.spanSum` over the trees of a forest whose leaves are numbered
`a, a + 1, …` from left to right. -/
def PlaneForest.spanSum (φ : ℕ → ℕ → ℕ → A) (a : ℕ) : PlaneForest α → A
  | [] => 0
  | t :: f => PlaneTree.spanSum φ a t + PlaneForest.spanSum φ (a + t.leafCount) f
end

variable (φ : ℕ → ℕ → ℕ → A) (a : ℕ)

@[simp] theorem PlaneForest.spanSum_nil : spanSum φ a ([] : PlaneForest α) = 0 := by
  rw [spanSum]

@[simp] theorem PlaneForest.spanSum_cons (t : PlaneTree α) (f : PlaneForest α) :
    spanSum φ a (t :: f) = t.spanSum φ a + spanSum φ (a + t.leafCount) f := by
  rw [spanSum]

namespace PlaneTree

/-- A tree with one vertex has no internal vertices. -/
@[simp] theorem spanSum_leaf (u : α) : (leaf u).spanSum φ a = 0 := by
  simp [leaf_def, spanSum]

/-- A root with children is an internal vertex that spans all the leaves. -/
@[simp] theorem spanSum_node_of_ne_nil (u : α) {ts : PlaneForest α} (h : ts ≠ []) :
    (node u ts).spanSum φ a =
      φ a (a + (node u ts).leafCount) ts.length + PlaneForest.spanSum φ a ts := by
  rw [spanSum, ite_eq_right h, leafCount_node_of_ne_nil _ h]

/-- Each vertex of a chain of `n` vertices with one child each above a tree spans all its leaves. -/
theorem spanSum_iterate_node_singleton (u : α) (t : PlaneTree α) (n : ℕ) :
    ((fun t ↦ node u [t])^[n] t).spanSum φ a =
      n • φ a (a + t.leafCount) 1 + t.spanSum φ a := by
  induction n with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply', ih, succ_nsmul', add_assoc]

end PlaneTree

mutual
/-- If the summand depends only on the number of children, then the sum over the internal vertices
is a sum over the nonzero letters of the depth-first word. -/
theorem PlaneTree.spanSum_eq_sum_map_degrees (g : ℕ → A) : ∀ (t : PlaneTree α) (a : ℕ),
    t.spanSum (fun _ _ k ↦ g k) a = ((t.degrees.filter (· ≠ 0)).map g).sum
  | .node u ts, a => by
    rw [spanSum, PlaneForest.spanSum_eq_sum_map_degrees g ts a]
    by_cases h : ts = [] <;> simp [h]
/-- If the summand depends only on the number of children, then the sum over the internal vertices
of a forest is a sum over the nonzero letters of its depth-first word. -/
theorem PlaneForest.spanSum_eq_sum_map_degrees (g : ℕ → A) : ∀ (f : PlaneForest α) (a : ℕ),
    PlaneForest.spanSum (fun _ _ k ↦ g k) a f =
      (((PlaneForest.degrees f).filter (· ≠ 0)).map g).sum
  | [], a => by simp
  | t :: f, a => by
    rw [PlaneForest.spanSum_cons, PlaneTree.spanSum_eq_sum_map_degrees g t a,
      PlaneForest.spanSum_eq_sum_map_degrees g f]
    simp
end

end Sum

namespace PlaneTree

/-- Summing `1` counts the internal vertices. -/
theorem spanSum_one (t : PlaneTree α) (a : ℕ) :
    t.spanSum (fun _ _ _ ↦ 1) a = t.degrees.countP (· ≠ 0) := by
  rw [t.spanSum_eq_sum_map_degrees fun _ ↦ 1]
  simp [List.countP_eq_length_filter]

/-- A tree is an `S`-tree if and only if no internal vertex has its number of children outside
`S`. -/
theorem spanSum_ite_mem_eq_zero_iff (S : Set ℕ) [DecidablePred (· ∈ S)] (t : PlaneTree α)
    (a : ℕ) : t.spanSum (fun _ _ k ↦ if k ∈ S then 0 else 1) a = 0 ↔ t.IsSTree S := by
  rw [t.spanSum_eq_sum_map_degrees fun k ↦ if k ∈ S then 0 else 1, List.sum_eq_zero_iff,
    isSTree_iff]
  simp [or_iff_not_imp_left]

end PlaneTree

/-! ### The pairs spanned by the internal vertices -/

/-- The pairs `(i, j)` spanned by the internal vertices of a tree whose leaves are numbered
`a, a + 1, …`, with multiplicities: the leaves of the subtree at the vertex are those from `i` to
`j - 1`. -/
def PlaneTree.spans (a : ℕ) (t : PlaneTree α) : Multiset (ℕ × ℕ) :=
  t.spanSum (fun i j _ ↦ {(i, j)}) a

/-- The pairs `(i, j)` spanned by the internal vertices of a forest whose leaves are numbered
`a, a + 1, …`, with multiplicities. -/
def PlaneForest.spans (a : ℕ) (f : PlaneForest α) : Multiset (ℕ × ℕ) :=
  spanSum (fun i j _ ↦ {(i, j)}) a f

namespace PlaneForest

/-- Unfolding lemma for `TauCeti.PlaneForest.spans`. -/
theorem spans_def (a : ℕ) (f : PlaneForest α) :
    spans a f = spanSum (fun i j _ ↦ {(i, j)}) a f := by
  rw [spans]

@[simp] theorem spans_nil (a : ℕ) : spans a ([] : PlaneForest α) = 0 := by
  simp [spans_def]

@[simp] theorem spans_cons (a : ℕ) (t : PlaneTree α) (f : PlaneForest α) :
    spans a (t :: f) = t.spans a + spans (a + t.leafCount) f := by
  simp [spans_def, PlaneTree.spans]

end PlaneForest

namespace PlaneTree

/-- Unfolding lemma for `TauCeti.PlaneTree.spans`. -/
theorem spans_def (a : ℕ) (t : PlaneTree α) :
    t.spans a = t.spanSum (fun i j _ ↦ {(i, j)}) a := by
  rw [spans]

@[simp] theorem spans_leaf (a : ℕ) (u : α) : (leaf u).spans a = 0 := by
  simp [spans_def]

/-- A root with children spans all the leaves. -/
@[simp] theorem spans_node_of_ne_nil (a : ℕ) (u : α) {ts : PlaneForest α} (h : ts ≠ []) :
    (node u ts).spans a = (a, a + (node u ts).leafCount) ::ₘ PlaneForest.spans a ts := by
  rw [spans_def, spanSum_node_of_ne_nil _ _ _ h, PlaneForest.spans_def, Multiset.singleton_add]

end PlaneTree

/-- The members of `M` are pairs `(i, j)` with `a ≤ i < j ≤ b`, and no two of them cross. -/
private def IsNoncrossing (a b : ℕ) (M : Multiset (ℕ × ℕ)) : Prop :=
  (∀ x ∈ M, a ≤ x.1 ∧ x.1 < x.2 ∧ x.2 ≤ b) ∧
    ∀ x ∈ M, ∀ y ∈ M, ¬(x.1 < y.1 ∧ y.1 < x.2 ∧ x.2 < y.2)

mutual
private theorem PlaneTree.isNoncrossing_spans : ∀ (t : PlaneTree α) (a : ℕ),
    IsNoncrossing a (a + t.leafCount) (t.spans a)
  | .node u ts, a => by
    have h := PlaneForest.isNoncrossing_spans ts a
    by_cases hts : ts = []
    · simp [hts, ← leaf_def, IsNoncrossing]
    · have hpos := (node u ts).leafCount_pos
      rw [spans_node_of_ne_nil _ _ hts]
      rw [leafCount_node_of_ne_nil _ hts] at hpos ⊢
      simp only [IsNoncrossing, Multiset.mem_cons] at h ⊢
      grind
private theorem PlaneForest.isNoncrossing_spans : ∀ (f : PlaneForest α) (a : ℕ),
    IsNoncrossing a (a + (f.map leafCount).sum) (PlaneForest.spans a f)
  | [], a => by simp [IsNoncrossing]
  | t :: f, a => by
    have h₁ := PlaneTree.isNoncrossing_spans t a
    have h₂ := PlaneForest.isNoncrossing_spans f (a + t.leafCount)
    rw [PlaneForest.spans_cons]
    simp only [IsNoncrossing, Multiset.mem_add, List.map_cons, List.sum_cons] at h₁ h₂ ⊢
    grind
end

namespace PlaneForest

variable {a : ℕ} {x y : ℕ × ℕ}

/-- A pair spanned in a forest is increasing and lies in the range of the leaves. -/
theorem le_and_lt_and_le_of_mem_spans {f : PlaneForest α} (hx : x ∈ spans a f) :
    a ≤ x.1 ∧ x.1 < x.2 ∧ x.2 ≤ a + (f.map leafCount).sum :=
  (isNoncrossing_spans f a).1 x hx

/-- The pairs spanned in a forest do not cross. -/
theorem not_lt_and_lt_and_lt_of_mem_spans {f : PlaneForest α} (hx : x ∈ spans a f)
    (hy : y ∈ spans a f) : ¬(x.1 < y.1 ∧ y.1 < x.2 ∧ x.2 < y.2) :=
  (isNoncrossing_spans f a).2 x hx y hy

end PlaneForest

namespace PlaneTree

variable {a : ℕ} {x y : ℕ × ℕ}

/-- A pair spanned in a tree is increasing and lies in the range of the leaves. -/
theorem le_and_lt_and_le_of_mem_spans {t : PlaneTree α} (hx : x ∈ t.spans a) :
    a ≤ x.1 ∧ x.1 < x.2 ∧ x.2 ≤ a + t.leafCount :=
  (t.isNoncrossing_spans a).1 x hx

/-- The pairs spanned in a tree do not cross. -/
theorem not_lt_and_lt_and_lt_of_mem_spans {t : PlaneTree α} (hx : x ∈ t.spans a)
    (hy : y ∈ t.spans a) : ¬(x.1 < y.1 ∧ y.1 < x.2 ∧ x.2 < y.2) :=
  (t.isNoncrossing_spans a).2 x hx y hy

end PlaneTree

/-! ### The spanned pairs determine the tree -/

namespace PlaneForest

/-- If two nonempty forests span the same pairs, then the first tree of one does not have fewer
leaves than the first tree of the other. -/
private theorem not_leafCount_lt {s t : PlaneTree α} {f g : PlaneForest α} {a : ℕ}
    (h : spans a (s :: f) = spans a (t :: g)) : ¬s.leafCount < t.leafCount := by
  intro hlt
  obtain ⟨u, ts⟩ := t
  have hpos := s.leafCount_pos
  have hts : ts ≠ [] := by
    rintro rfl
    rw [← leaf_def, leafCount_leaf] at hlt
    omega
  have hmem : (a, a + (node u ts).leafCount) ∈ spans a (s :: f) := by
    rw [h, spans_cons, spans_node_of_ne_nil _ _ hts]
    simp
  rw [spans_cons, Multiset.mem_add] at hmem
  rcases hmem with hmem | hmem
  · have := PlaneTree.le_and_lt_and_le_of_mem_spans hmem
    simp only at this
    omega
  · have := le_and_lt_and_le_of_mem_spans hmem
    simp only at this
    omega

/-- The pairs spanned in the first tree of a forest are those that end at or before its last
leaf. -/
private theorem filter_spans_cons (t : PlaneTree α) (f : PlaneForest α) (a : ℕ) :
    (spans a (t :: f)).filter (fun x ↦ x.2 ≤ a + t.leafCount) = t.spans a := by
  rw [spans_cons, Multiset.filter_add, Multiset.filter_eq_self.2
    fun x hx ↦ (PlaneTree.le_and_lt_and_le_of_mem_spans hx).2.2, Multiset.filter_eq_nil.2,
    add_zero]
  intro x hx
  have := le_and_lt_and_le_of_mem_spans hx
  omega

/-- An unlabelled plane forest, that is, one whose labels are in a type with at most one element, is
determined by its number of leaves and the pairs spanned by its internal vertices. -/
theorem eq_of_spans_eq [Subsingleton α] (f : PlaneForest α) : ∀ (g : PlaneForest α) (a : ℕ),
    (f.map leafCount).sum = (g.map leafCount).sum → spans a f = spans a g → f = g := by
  induction hn : size f using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  intro g a hL h
  match f, g with
  | [], [] => rfl
  | [], t :: g => have := t.leafCount_pos; simp at hL; omega
  | t :: f, [] => have := t.leafCount_pos; simp at hL; omega
  | s :: f, t :: g =>
    have hst : s.leafCount = t.leafCount :=
      le_antisymm (not_lt.1 (not_leafCount_lt h.symm)) (not_lt.1 (not_leafCount_lt h))
    have h₁ : s.spans a = t.spans a := by
      rw [← filter_spans_cons s f, ← filter_spans_cons t g, h, hst]
    have h₂ : spans (a + s.leafCount) f = spans (a + s.leafCount) g := by
      rw [spans_cons, spans_cons, h₁, ← hst] at h
      exact add_left_cancel h
    have hsize := s.size_pos
    rw [size_cons] at hn
    obtain rfl : f = g := ih (size f) (by omega) f rfl g _ (by simpa [hst] using hL) h₂
    congr 1
    obtain ⟨u, ts⟩ := s
    obtain ⟨v, us⟩ := t
    obtain rfl := Subsingleton.elim u v
    by_cases hts : ts = [] <;> by_cases hus : us = []
    · rw [hts, hus]
    · simp [hts, ← leaf_def, spans_node_of_ne_nil _ _ hus] at h₁
    · simp [hus, ← leaf_def, spans_node_of_ne_nil _ _ hts] at h₁
    · rw [spans_node_of_ne_nil _ _ hts, spans_node_of_ne_nil _ _ hus, hst,
        Multiset.cons_inj_right] at h₁
      rw [leafCount_node_of_ne_nil _ hts, leafCount_node_of_ne_nil _ hus] at hst
      rw [ih (size ts) (by rw [size_node] at hn; rw [size_def]; omega) ts rfl us a hst h₁]

end PlaneForest

/-- **An unlabelled plane tree is determined by the pairs spanned by its internal vertices**, with
multiplicities. -/
theorem PlaneTree.spans_injective [Subsingleton α] (a : ℕ) :
    Function.Injective (spans a : PlaneTree α → Multiset (ℕ × ℕ)) := by
  have hle : ∀ s t : PlaneTree α, s.spans a = t.spans a → s.leafCount ≤ t.leafCount := by
    rintro ⟨u, ts⟩ t h
    by_cases hts : ts = []
    · rw [hts, ← leaf_def, leafCount_leaf]
      exact t.leafCount_pos
    · rw [spans_node_of_ne_nil _ _ hts] at h
      have := (le_and_lt_and_le_of_mem_spans (h ▸ Multiset.mem_cons_self _ _)).2.2
      simp only at this
      omega
  intro s t h
  exact List.singleton_injective (PlaneForest.eq_of_spans_eq [s] [t] a
    (by simpa using (hle s t h).antisymm (hle t s h.symm)) (by simpa using h))

end TauCeti
