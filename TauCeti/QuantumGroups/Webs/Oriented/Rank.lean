/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.WebExpr.EraseZero
public import TauCeti.KnotTheory.Foam.WebExpr.Symmetry
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Signed words and raw webs at rank `N`

The oriented `gl(N)` web category is presented on raw web expressions with natural labels. Its
objects are the words of signed labels in `{1, …, N}`, the `N`-labelled strand being the
determinant rather than the unit. Its generating webs carry edge labels in `{0, …, N}`, an edge
labelled `0` is deleted, and a web with an edge labelled above `N` is zero.

This file states these rank conditions on the syntax `WebBoundary ℕ` and `WebExpr ℕ`:

* `WebBoundary.IsRank N s`: every label of the word `s` lies in `{1, …, N}`. Such words are
  closed under concatenation and duality, and are fixed by zero-label erasure; they come from
  words with labels in `ℕ+` (`WebBoundary.IsRank.map_coeAddHom_toPNat`).
* `WebExpr.IsRank N f`: every edge label of `f` is at most `N`. The rank condition is checked
  generator by generator, is preserved by reflections and rotations, and holds for an expression
  exactly when it holds for its zero-label erasure (`WebExpr.isRank_eraseZero`). The boundary
  words of a web of rank `N` have labels at most `N`.

The conventions are those of S. Cautis, J. Kamnitzer and S. Morrison, *Webs and quantum skew Howe
duality*, Math. Ann. 360 (2014), §2.1, and of D. Tubbenhauer, P. Vaz and P. Wedrich,
*Super q-Howe duality and web categories*, Algebr. Geom. Topol. 17 (2017).
-/

public section

namespace TauCeti

namespace WebBoundary

/-- A word of signed labels has rank `N` when each of its labels lies in `{1, …, N}`. These are
the objects of the oriented `gl(N)` web category. -/
def IsRank (N : ℕ) (s : WebBoundary ℕ) : Prop := ∀ x ∈ s, 0 < x.1 ∧ x.1 ≤ N

variable {N : ℕ} {s s' : WebBoundary ℕ}

theorem isRank_iff : s.IsRank N ↔ ∀ x ∈ s, 0 < x.1 ∧ x.1 ≤ N := Iff.rfl

@[simp] theorem isRank_nil : IsRank N [] := by simp [IsRank]

@[simp] theorem isRank_cons (a : ℕ) (b : Bool) :
    IsRank N ((a, b) :: s) ↔ (0 < a ∧ a ≤ N) ∧ IsRank N s := by
  simp [IsRank]

@[simp] theorem isRank_append : IsRank N (s ++ s') ↔ IsRank N s ∧ IsRank N s' :=
  List.forall_mem_append

/-- The dual word, with reversed order and flipped orientations, has the same rank. -/
@[simp] theorem isRank_invRev : IsRank N (FreeGroup.invRev s) ↔ IsRank N s := by
  simp only [IsRank, FreeGroup.invRev, List.mem_reverse, List.forall_mem_map]

theorem IsRank.mono {M : ℕ} (h : s.IsRank M) (hMN : M ≤ N) : s.IsRank N :=
  fun x hx ↦ ⟨(h x hx).1, (h x hx).2.trans hMN⟩

/-- A word of rank `N` is fixed by zero-label erasure. -/
theorem IsRank.eraseZero_eq (h : s.IsRank N) : s.eraseZero = s :=
  eraseZero_eq_self.2 fun x hx ↦ (h x hx).1.ne'

/-- A word of rank `N` is the transport of a word with labels in `ℕ+`. -/
theorem IsRank.map_coeAddHom_toPNat (h : s.IsRank N) :
    s.toPNat.map (Prod.map PNat.coeAddHom _root_.id) = s := by
  rw [WebBoundary.map_coeAddHom_toPNat, h.eraseZero_eq]

end WebBoundary

namespace WebExpr

variable {N : ℕ} {s t r : WebBoundary ℕ}

/-- A raw web has rank `N` when every edge carries a label in `{0, …, N}`. -/
def IsRank (N : ℕ) (f : WebExpr ℕ s t) : Prop := ∀ a ∈ f.labels, a ≤ N

theorem isRank_iff (f : WebExpr ℕ s t) : f.IsRank N ↔ ∀ a ∈ f.labels, a ≤ N := Iff.rfl

@[simp] theorem isRank_id (s : WebBoundary ℕ) : (id s).IsRank N ↔ ∀ x ∈ s, x.1 ≤ N := by
  simp only [IsRank, labels_id, List.forall_mem_map]

@[simp] theorem isRank_cup (a : ℕ) (b : Bool) : (cup a b).IsRank N ↔ a ≤ N := by
  simp [IsRank]

@[simp] theorem isRank_cap (a : ℕ) (b : Bool) : (cap a b).IsRank N ↔ a ≤ N := by
  simp [IsRank]

/-- At a vertex only the large label needs to be bounded. -/
@[simp] theorem isRank_merge {a b c : ℕ} (h : a + b = c) : (merge h).IsRank N ↔ c ≤ N := by
  simp only [IsRank, labels_merge, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  omega

/-- At a vertex only the large label needs to be bounded. -/
@[simp] theorem isRank_split {a b c : ℕ} (h : a + b = c) : (split h).IsRank N ↔ c ≤ N := by
  simp only [IsRank, labels_split, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  omega

@[simp] theorem isRank_comp (f : WebExpr ℕ s t) (g : WebExpr ℕ t r) :
    (comp f g).IsRank N ↔ f.IsRank N ∧ g.IsRank N := by
  simp [IsRank, or_imp, forall_and]

@[simp] theorem isRank_tensor {s' t'} (f : WebExpr ℕ s t) (g : WebExpr ℕ s' t') :
    (tensor f g).IsRank N ↔ f.IsRank N ∧ g.IsRank N := by
  simp [IsRank, or_imp, forall_and]

@[simp] theorem isRank_cast {s' t' : WebBoundary ℕ} (hs : s = s') (ht : t = t')
    (f : WebExpr ℕ s t) : (f.cast hs ht).IsRank N ↔ f.IsRank N := by
  simp [IsRank]

@[simp] theorem isRank_flip (f : WebExpr ℕ s t) : f.flip.IsRank N ↔ f.IsRank N := by
  simp [IsRank]

/-- The mirror image has the same rank. -/
@[simp] theorem isRank_mirror (f : WebExpr ℕ s t) : f.mirror.IsRank N ↔ f.IsRank N := by
  simp [IsRank]

/-- Rotation by a half turn preserves the rank: the added cups and caps carry boundary labels of
the expression. -/
@[simp] theorem isRank_rotate (f : WebExpr ℕ s t) : f.rotate.IsRank N ↔ f.IsRank N := by
  simp [IsRank]

/-- The full turn preserves the rank. -/
@[simp] theorem isRank_fullTurn (f : WebExpr ℕ s t) : f.fullTurn.IsRank N ↔ f.IsRank N := by
  simp [IsRank]

theorem IsRank.mono {M : ℕ} {f : WebExpr ℕ s t} (h : f.IsRank M) (hMN : M ≤ N) :
    f.IsRank N :=
  fun a ha ↦ (h a ha).trans hMN

/-- Zero-label erasure neither creates nor removes edges labelled above `N`. -/
@[simp] theorem isRank_eraseZero (f : WebExpr ℕ s t) : f.eraseZero.IsRank N ↔ f.IsRank N := by
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ h a ((mem_labels_eraseZero f).1 ha).1⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · exact Nat.zero_le N
  · exact h a ((mem_labels_eraseZero f).2 ⟨ha, ha0⟩)

/-- The source labels of a web of rank `N` are at most `N`. -/
theorem IsRank.le_of_mem_source {f : WebExpr ℕ s t} (h : f.IsRank N) {x : ℕ × Bool}
    (hx : x ∈ s) : x.1 ≤ N :=
  h _ (f.mem_labels_of_mem_source hx)

/-- The target labels of a web of rank `N` are at most `N`. -/
theorem IsRank.le_of_mem_target {f : WebExpr ℕ s t} (h : f.IsRank N) {x : ℕ × Bool}
    (hx : x ∈ t) : x.1 ≤ N :=
  h _ (f.mem_labels_of_mem_target hx)

/-- The merge `1↑ 2↑ → 3↑` has rank `3`. -/
example : (merge (a := 1) (b := 2) (c := 3) rfl).IsRank 3 := by simp

/-- The merge `1↑ 2↑ → 3↑` does not have rank `2`. -/
example : ¬(merge (a := 1) (b := 2) (c := 3) rfl).IsRank 2 := by simp

/-- There is no raw web from `1↑ 1↑` to the empty word: the weights `2` and `0` differ. -/
example : IsEmpty (WebExpr ℕ [(1, true), (1, true)] []) :=
  ⟨fun f ↦ by simpa using (f.map (Nat.castAddMonoidHom ℤ).toAddHom).weight_eq⟩

/-- A cup `∅ → 2↑ 2↓` is unchanged by erasure. -/
example : (cup 2 true).eraseZero = (cup 2 true).cast (by simp) (by simp) := by
  simp

end WebExpr

end TauCeti
