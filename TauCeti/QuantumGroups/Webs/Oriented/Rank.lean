/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.WebExpr.Closure
public import TauCeti.KnotTheory.Foam.WebExpr.ZeroErasure

/-!
# Signed words and raw webs at rank `N`

The oriented `gl(N)` web category has as objects the signed words whose labels lie in
`{1, …, N}`, and its morphisms are presented by webs whose edges carry labels in `{0, …, N}`:
an edge labelled `0` is erased, and an edge labelled above `N` makes a web vanish. This file
records these two rank conditions on the raw syntax `WebBoundary ℕ` and `WebExpr ℕ`.

* `WebBoundary.IsRank N s`: every label of the word `s` lies in `{1, …, N}`. Such words have
  no `0`-labelled strand, are unchanged by `WebBoundary.eraseZero`, and their duals have rank
  `N` as well.
* `WebExpr.IsRank N f`: every edge of the raw web `f` carries a label at most `N`. At a
  trivalent vertex it suffices to bound the large label. Rank is preserved by stacking,
  side-by-side placement, reflection and the erasure of `0`-labelled edges, and it bounds the
  labels of the boundary words.

By `WebExpr.zero_notMem_labels_eraseZero` and `WebExpr.toPNat`, the erasure of a raw web of rank
`N` is a web with positive labels, and its boundary words are those of `f` when these have rank
`N`. The signed weight of the boundary words is conserved: for natural labels this is
`WebExpr.weight_eq` applied to the relabelling `WebExpr.map` along the cast `ℕ → ℤ`.

The conventions are those of S. Cautis, J. Kamnitzer and S. Morrison, *Webs and quantum skew
Howe duality*, Math. Ann. 360 (2014), §2.1.
-/

public section

namespace TauCeti

namespace WebBoundary

variable {N M : ℕ} {s s' : WebBoundary ℕ}

/-- A signed word has rank `N` when each of its labels lies in `{1, …, N}`. -/
def IsRank (N : ℕ) (s : WebBoundary ℕ) : Prop := ∀ x ∈ s, 1 ≤ x.1 ∧ x.1 ≤ N

theorem isRank_iff : IsRank N s ↔ ∀ x ∈ s, 1 ≤ x.1 ∧ x.1 ≤ N := Iff.rfl

instance (N : ℕ) : DecidablePred (IsRank N) :=
  fun s ↦ decidable_of_iff (∀ x ∈ s, 1 ≤ x.1 ∧ x.1 ≤ N) isRank_iff.symm

@[simp] theorem isRank_nil : IsRank N [] := by simp [isRank_iff]

@[simp] theorem isRank_cons (a : ℕ) (b : Bool) :
    IsRank N ((a, b) :: s) ↔ 1 ≤ a ∧ a ≤ N ∧ IsRank N s := by
  simp [isRank_iff, and_assoc]

@[simp] theorem isRank_append : IsRank N (s ++ s') ↔ IsRank N s ∧ IsRank N s' := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ h x (List.mem_append_left _ hx), fun x hx ↦
    h x (List.mem_append_right _ hx)⟩, fun h x hx ↦ (List.mem_append.1 hx).elim (h.1 x) (h.2 x)⟩

/-- The dual word, with reversed order and directions, has the same rank. -/
@[simp] theorem isRank_invRev : IsRank N (FreeGroup.invRev s) ↔ IsRank N s := by
  simp only [isRank_iff, FreeGroup.invRev, List.mem_reverse, List.mem_map, Prod.exists,
    forall_exists_index, and_imp, Prod.forall, Prod.mk.injEq]
  exact ⟨fun h a b hab ↦ h a (!b) a b hab rfl rfl,
    fun h a b c d hcd hca _ ↦ hca ▸ h c d hcd⟩

theorem IsRank.mono (hs : IsRank N s) (h : N ≤ M) : IsRank M s :=
  fun x hx ↦ ⟨(hs x hx).1, (hs x hx).2.trans h⟩

/-- A word of rank `N` has no `0`-labelled strand. -/
theorem IsRank.fst_ne_zero (hs : IsRank N s) {x : ℕ × Bool} (hx : x ∈ s) : x.1 ≠ 0 :=
  Nat.one_le_iff_ne_zero.1 (hs x hx).1

/-- A word of rank `N` is unchanged by the erasure of `0`-labelled strands. -/
theorem IsRank.eraseZero_eq (hs : IsRank N s) : s.eraseZero = s :=
  eraseZero_eq_self_iff.2 fun _ ↦ hs.fst_ne_zero

end WebBoundary

namespace WebExpr

variable {N M : ℕ} {s t r : WebBoundary ℕ}

/-- A raw web has rank `N` when every edge carries a label in `{0, …, N}`. -/
def IsRank (N : ℕ) (f : WebExpr ℕ s t) : Prop := ∀ a ∈ f.labels, a ≤ N

theorem isRank_iff (f : WebExpr ℕ s t) : f.IsRank N ↔ ∀ a ∈ f.labels, a ≤ N := Iff.rfl

@[simp] theorem isRank_id (s : WebBoundary ℕ) : (id s).IsRank N ↔ ∀ x ∈ s, x.1 ≤ N := by
  simp [isRank_iff, or_imp, forall_and]

@[simp] theorem isRank_cup (a : ℕ) (b : Bool) : (cup a b).IsRank N ↔ a ≤ N := by
  simp [isRank_iff]

@[simp] theorem isRank_cap (a : ℕ) (b : Bool) : (cap a b).IsRank N ↔ a ≤ N := by
  simp [isRank_iff]

/-- At a merge it suffices to bound the large label. -/
@[simp] theorem isRank_merge {a b c : ℕ} (h : a + b = c) : (merge h).IsRank N ↔ c ≤ N := by
  simp only [isRank_iff, labels_merge, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton, forall_eq_or_imp, forall_eq]
  omega

/-- At a split it suffices to bound the large label. -/
@[simp] theorem isRank_split {a b c : ℕ} (h : a + b = c) : (split h).IsRank N ↔ c ≤ N := by
  simp only [isRank_iff, labels_split, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton, forall_eq_or_imp, forall_eq]
  omega

@[simp] theorem isRank_comp (f : WebExpr ℕ s t) (g : WebExpr ℕ t r) :
    (comp f g).IsRank N ↔ f.IsRank N ∧ g.IsRank N := by
  simp [isRank_iff, or_imp, forall_and]

@[simp] theorem isRank_tensor {s' t' : WebBoundary ℕ} (f : WebExpr ℕ s t)
    (g : WebExpr ℕ s' t') : (tensor f g).IsRank N ↔ f.IsRank N ∧ g.IsRank N := by
  simp [isRank_iff, or_imp, forall_and]

@[simp] theorem isRank_cast {s' t' : WebBoundary ℕ} (hs : s = s') (ht : t = t')
    (f : WebExpr ℕ s t) : (f.cast hs ht).IsRank N ↔ f.IsRank N := by
  simp [isRank_iff]

/-- Reflection preserves the rank of a raw web. -/
@[simp] theorem isRank_flip (f : WebExpr ℕ s t) : f.flip.IsRank N ↔ f.IsRank N := by
  simp [isRank_iff]

theorem IsRank.mono {f : WebExpr ℕ s t} (hf : f.IsRank N) (h : N ≤ M) : f.IsRank M :=
  fun a ha ↦ (hf a ha).trans h

/-- Erasing the `0`-labelled edges of a raw web of rank `N` gives a raw web of rank `N`. -/
theorem IsRank.eraseZero {f : WebExpr ℕ s t} (hf : f.IsRank N) : f.eraseZero.IsRank N :=
  fun a ha ↦ hf a (Multiset.mem_of_le f.labels_eraseZero_le ha)

/-- The labels of the source word of a raw web of rank `N` are at most `N`. -/
theorem IsRank.fst_le_of_mem_source {f : WebExpr ℕ s t} (hf : f.IsRank N) {x : ℕ × Bool}
    (hx : x ∈ s) : x.1 ≤ N :=
  hf _ (f.fst_mem_labels_of_mem_source hx)

/-- The labels of the target word of a raw web of rank `N` are at most `N`. -/
theorem IsRank.fst_le_of_mem_target {f : WebExpr ℕ s t} (hf : f.IsRank N) {x : ℕ × Bool}
    (hx : x ∈ t) : x.1 ≤ N :=
  hf _ (f.fst_mem_labels_of_mem_target hx)

end WebExpr

end TauCeti
