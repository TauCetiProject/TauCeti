/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.ClosedWeb.Labeled
public import TauCeti.KnotTheory.Foam.WebBoundary
public import TauCeti.Logic.Equiv.Trace
import Mathlib.Tactic.FinCases

/-!
# Labelled webs with boundary

A web from the signed boundary word `s` (at the bottom) to `t` (at the top) is a finite oriented
trivalent graph with vertex-free circles, whose interval edges may also end at the positions of
the two boundary words. An upward strand of `s` and a downward strand of `t` are the sources of
their edges; a downward strand of `s` and an upward strand of `t` are their targets.

`WebWithBoundary Λ s t` records such a web by its merge and split vertices and the bijection
`next` from edge sources to edge targets. Each interval edge is determined by its source, so the
labels of interval edges are a function on sources. At a merge the outgoing end is the end of odd
orientation, followed in cyclic order by the two incoming ends; at a split the incoming end is
followed by the two outgoing ends. The ordered vertex rule `a + b = c` is imposed at both, and
boundary edges carry the labels of their boundary positions.

The elementary webs are identity strands, oriented cups and caps, and upward merges and splits.
Webs are placed side by side by `WebWithBoundary.tensor` and stacked by `WebWithBoundary.comp`.
Stacking joins the edges at the common boundary word by `Equiv.trace`: following an edge across
the middle word may pass through it several times before it leaves at an outer end, and the
edges which never leave close up into new vertex-free circles. Without boundary,
`WebWithBoundary.toClosedWeb` is a `LabeledClosedWeb`.

The webs and their slot conventions are those of Goertz–Marino–Wedrich, *Monoidal 2-categories
from foam evaluation*, arXiv:2602.11120v1, Definitions 3.4 and 3.12; the elementary webs are the
generators of their Definition 4.2.
-/

public section

namespace TauCeti

universe w

variable {Λ : Type w}

open WebBoundary

/-- A labelled web from the boundary word `s` at the bottom to `t` at the top.

Edge sources are the outgoing ends of merges, the two outgoing ends of splits, the upward
positions of `s` and the downward positions of `t`; edge targets are the two incoming ends of
merges, the incoming ends of splits, the downward positions of `s` and the upward positions of
`t`. An interval edge is recorded by its source, and `next` gives its target. Labels of interval
edges are stored on sources. At a merge, the labels of the two incoming ends in their cyclic
order add up to the outgoing label; at a split, the labels of the two outgoing ends add up to the
incoming label. -/
structure WebWithBoundary (Λ : Type w) [Add Λ] (s t : WebBoundary Λ) where
  /-- Merge vertices: two incoming ends and one outgoing end. -/
  Merge : Type
  /-- Split vertices: one incoming end and two outgoing ends. -/
  Split : Type
  /-- Vertex-free circles. -/
  Circle : Type
  /-- There are finitely many merges. -/
  [finiteMerge : Finite Merge]
  /-- There are finitely many splits. -/
  [finiteSplit : Finite Split]
  /-- There are finitely many vertex-free circles. -/
  [finiteCircle : Finite Circle]
  /-- The target of the interval edge with a given source. -/
  next : Merge ⊕ Split × Fin 2 ⊕ Port s true ⊕ Port t false ≃
    Merge × Fin 2 ⊕ Split ⊕ Port s false ⊕ Port t true
  /-- The label of the interval edge with a given source. -/
  label : Merge ⊕ Split × Fin 2 ⊕ Port s true ⊕ Port t false → Λ
  /-- The label of each vertex-free circle. -/
  circleLabel : Circle → Λ
  /-- The ordered vertex rule at merges. -/
  merge_add : ∀ v, label (next.symm (.inl (v, 0))) + label (next.symm (.inl (v, 1))) =
    label (.inl v)
  /-- The ordered vertex rule at splits. -/
  split_add : ∀ v, label (.inr (.inl (v, 0))) + label (.inr (.inl (v, 1))) =
    label (next.symm (.inr (.inl v)))
  /-- Edges leaving upward positions of the source word carry their labels. -/
  label_source_up : ∀ p, label (.inr (.inr (.inl p))) = s[p.val].1
  /-- Edges leaving downward positions of the target word carry their labels. -/
  label_target_down : ∀ p, label (.inr (.inr (.inr p))) = t[p.val].1
  /-- Edges arriving at downward positions of the source word carry their labels. -/
  label_source_down : ∀ p, label (next.symm (.inr (.inr (.inl p)))) = s[p.val].1
  /-- Edges arriving at upward positions of the target word carry their labels. -/
  label_target_up : ∀ p, label (next.symm (.inr (.inr (.inr p)))) = t[p.val].1

namespace WebWithBoundary

attribute [instance] finiteMerge finiteSplit finiteCircle

variable [Add Λ] {s t r s' t' : WebBoundary Λ}

/-- Edge sources of a web with boundary. -/
abbrev Tail (W : WebWithBoundary Λ s t) : Type :=
  W.Merge ⊕ W.Split × Fin 2 ⊕ Port s true ⊕ Port t false

/-- Edge targets of a web with boundary. -/
abbrev Head (W : WebWithBoundary Λ s t) : Type :=
  W.Merge × Fin 2 ⊕ W.Split ⊕ Port s false ⊕ Port t true

/-- The label of the interval edge with a given target. -/
def headLabel (W : WebWithBoundary Λ s t) (h : W.Head) : Λ := W.label (W.next.symm h)

theorem headLabel_def (W : WebWithBoundary Λ s t) (h : W.Head) :
    W.headLabel h = W.label (W.next.symm h) := (rfl)

@[simp] theorem headLabel_next (W : WebWithBoundary Λ s t) (x : W.Tail) :
    W.headLabel (W.next x) = W.label x := by
  simp [headLabel]

/-- The ordered vertex rule at a merge, in terms of the labels at edge targets. -/
theorem headLabel_add_headLabel (W : WebWithBoundary Λ s t) (v : W.Merge) :
    W.headLabel (.inl (v, 0)) + W.headLabel (.inl (v, 1)) = W.label (.inl v) :=
  W.merge_add v

/-- The ordered vertex rule at a split, in terms of the label at its incoming end. -/
theorem label_add_label (W : WebWithBoundary Λ s t) (v : W.Split) :
    W.label (.inr (.inl (v, 0))) + W.label (.inr (.inl (v, 1))) = W.headLabel (.inr (.inl v)) :=
  W.split_add v

theorem headLabel_source_down (W : WebWithBoundary Λ s t) (p : Port s false) :
    W.headLabel (.inr (.inr (.inl p))) = s[p.val].1 :=
  W.label_source_down p

theorem headLabel_target_up (W : WebWithBoundary Λ s t) (p : Port t true) :
    W.headLabel (.inr (.inr (.inr p))) = t[p.val].1 :=
  W.label_target_up p

/-! ### Elementary webs -/

section Elementary

/-- The bijection from sources to targets of identity strands. -/
private def idNext (s : WebBoundary Λ) :
    PEmpty ⊕ PEmpty × Fin 2 ⊕ Port s true ⊕ Port s false ≃
      PEmpty × Fin 2 ⊕ PEmpty ⊕ Port s false ⊕ Port s true where
  toFun
    | .inl v => v.elim
    | .inr (.inl v) => v.1.elim
    | .inr (.inr (.inl p)) => .inr (.inr (.inr p))
    | .inr (.inr (.inr p)) => .inr (.inr (.inl p))
  invFun
    | .inl v => v.1.elim
    | .inr (.inl v) => v.elim
    | .inr (.inr (.inl p)) => .inr (.inr (.inr p))
    | .inr (.inr (.inr p)) => .inr (.inr (.inl p))
  left_inv := by rintro (v | v | p | p) <;> first | exact v.elim | exact v.1.elim | rfl
  right_inv := by rintro (v | v | p | p) <;> first | exact v.elim | exact v.1.elim | rfl

/-- Labels of identity strands. -/
private def idLabel (s : WebBoundary Λ) : PEmpty ⊕ PEmpty × Fin 2 ⊕ Port s true ⊕ Port s false → Λ
  | .inl v => v.elim
  | .inr (.inl v) => v.1.elim
  | .inr (.inr (.inl p)) => s[p.val].1
  | .inr (.inr (.inr p)) => s[p.val].1

/-- Straight strands from a word to itself. -/
def id (s : WebBoundary Λ) : WebWithBoundary Λ s s where
  Merge := PEmpty
  Split := PEmpty
  Circle := PEmpty
  next := idNext s
  label := idLabel s
  circleLabel := PEmpty.elim
  merge_add v := v.elim
  split_add v := v.elim
  label_source_up _ := (rfl)
  label_target_down _ := (rfl)
  label_source_down _ := (rfl)
  label_target_up _ := (rfl)

/-- The bijection from sources to targets of a cup. -/
private def cupNext (a : Λ) (b : Bool) :
    PEmpty ⊕ PEmpty × Fin 2 ⊕ Port ([] : WebBoundary Λ) true ⊕
        Port ([(a, b), (a, !b)] : WebBoundary Λ) false ≃
      PEmpty × Fin 2 ⊕ PEmpty ⊕ Port ([] : WebBoundary Λ) false ⊕
        Port ([(a, b), (a, !b)] : WebBoundary Λ) true where
  toFun
    | .inl v => v.elim
    | .inr (.inl v) => v.1.elim
    | .inr (.inr (.inl p)) => isEmptyElim p
    | .inr (.inr (.inr p)) => .inr (.inr (.inr (cupPortEquiv a b p)))
  invFun
    | .inl v => v.1.elim
    | .inr (.inl v) => v.elim
    | .inr (.inr (.inl p)) => isEmptyElim p
    | .inr (.inr (.inr p)) => .inr (.inr (.inr ((cupPortEquiv a b).symm p)))
  left_inv := by
    rintro (v | v | p | p)
    · exact v.elim
    · exact v.1.elim
    · exact isEmptyElim p
    · simp
  right_inv := by
    rintro (v | v | p | p)
    · exact v.1.elim
    · exact v.elim
    · exact isEmptyElim p
    · simp

/-- An oriented cup: the edge joins the two positions of `[(a, b), (a, !b)]`. -/
def cup (a : Λ) (b : Bool) : WebWithBoundary Λ [] [(a, b), (a, !b)] where
  Merge := PEmpty
  Split := PEmpty
  Circle := PEmpty
  next := cupNext a b
  label _ := a
  circleLabel := PEmpty.elim
  merge_add v := v.elim
  split_add v := v.elim
  label_source_up p := isEmptyElim p
  label_target_down p := (getElem_cupWord_fst a b p.val).symm
  label_source_down p := isEmptyElim p
  label_target_up p := (getElem_cupWord_fst a b p.val).symm

/-- The bijection from sources to targets of a cap. -/
private def capNext (a : Λ) (b : Bool) :
    PEmpty ⊕ PEmpty × Fin 2 ⊕ Port ([(a, b), (a, !b)] : WebBoundary Λ) true ⊕
        Port ([] : WebBoundary Λ) false ≃
      PEmpty × Fin 2 ⊕ PEmpty ⊕ Port ([(a, b), (a, !b)] : WebBoundary Λ) false ⊕
        Port ([] : WebBoundary Λ) true where
  toFun
    | .inl v => v.elim
    | .inr (.inl v) => v.1.elim
    | .inr (.inr (.inl p)) => .inr (.inr (.inl ((cupPortEquiv a b).symm p)))
    | .inr (.inr (.inr p)) => isEmptyElim p
  invFun
    | .inl v => v.1.elim
    | .inr (.inl v) => v.elim
    | .inr (.inr (.inl p)) => .inr (.inr (.inl (cupPortEquiv a b p)))
    | .inr (.inr (.inr p)) => isEmptyElim p
  left_inv := by
    rintro (v | v | p | p)
    · exact v.elim
    · exact v.1.elim
    · simp
    · exact isEmptyElim p
  right_inv := by
    rintro (v | v | p | p)
    · exact v.1.elim
    · exact v.elim
    · simp
    · exact isEmptyElim p

/-- An oriented cap: the edge joins the two positions of `[(a, b), (a, !b)]`. -/
def cap (a : Λ) (b : Bool) : WebWithBoundary Λ [(a, b), (a, !b)] [] where
  Merge := PEmpty
  Split := PEmpty
  Circle := PEmpty
  next := capNext a b
  label _ := a
  circleLabel := PEmpty.elim
  merge_add v := v.elim
  split_add v := v.elim
  label_source_up p := (getElem_cupWord_fst a b p.val).symm
  label_target_down p := isEmptyElim p
  label_source_down p := (getElem_cupWord_fst a b p.val).symm
  label_target_up p := isEmptyElim p

/-- The bijection from sources to targets of an upward merge. -/
private def mergeNext (a b c : Λ) :
    PUnit ⊕ PEmpty × Fin 2 ⊕ Port ([(a, true), (b, true)] : WebBoundary Λ) true ⊕
        Port ([(c, true)] : WebBoundary Λ) false ≃
      PUnit × Fin 2 ⊕ PEmpty ⊕ Port ([(a, true), (b, true)] : WebBoundary Λ) false ⊕
        Port ([(c, true)] : WebBoundary Λ) true where
  toFun
    | .inl _ => .inr (.inr (.inr default))
    | .inr (.inl v) => v.1.elim
    | .inr (.inr (.inl p)) => .inl (PUnit.unit, p.val)
    | .inr (.inr (.inr p)) => isEmptyElim p
  invFun
    | .inl (_, i) => .inr (.inr (.inl ⟨i, by fin_cases i <;> rfl⟩))
    | .inr (.inl v) => v.elim
    | .inr (.inr (.inl p)) => isEmptyElim p
    | .inr (.inr (.inr _)) => .inl PUnit.unit
  left_inv := by
    rintro (_ | v | p | p)
    · rfl
    · exact v.1.elim
    · rfl
    · exact isEmptyElim p
  right_inv := by
    rintro (_ | v | p | p)
    · rfl
    · exact v.elim
    · exact isEmptyElim p
    · simp only [Sum.inr.injEq]
      exact Subsingleton.elim _ _

/-- Labels of an upward merge. -/
private def mergeLabel (a b c : Λ) :
    PUnit ⊕ PEmpty × Fin 2 ⊕ Port ([(a, true), (b, true)] : WebBoundary Λ) true ⊕
        Port ([(c, true)] : WebBoundary Λ) false → Λ
  | .inl _ => c
  | .inr (.inl v) => v.1.elim
  | .inr (.inr (.inl p)) => ([(a, true), (b, true)] : WebBoundary Λ)[p.val].1
  | .inr (.inr (.inr p)) => isEmptyElim p

/-- An upward merge of strands labelled `a` and `b`, in this order, into one labelled `c`. -/
def merge {a b c : Λ} (h : a + b = c) : WebWithBoundary Λ [(a, true), (b, true)] [(c, true)] where
  Merge := PUnit
  Split := PEmpty
  Circle := PEmpty
  next := mergeNext a b c
  label := mergeLabel a b c
  circleLabel := PEmpty.elim
  merge_add _ := h
  split_add v := v.elim
  label_source_up _ := (rfl)
  label_target_down p := isEmptyElim p
  label_source_down p := isEmptyElim p
  label_target_up p := by
    rw [Subsingleton.elim p default]
    rfl

/-- The bijection from sources to targets of an upward split. -/
private def splitNext (a b c : Λ) :
    PEmpty ⊕ PUnit × Fin 2 ⊕ Port ([(c, true)] : WebBoundary Λ) true ⊕
        Port ([(a, true), (b, true)] : WebBoundary Λ) false ≃
      PEmpty × Fin 2 ⊕ PUnit ⊕ Port ([(c, true)] : WebBoundary Λ) false ⊕
        Port ([(a, true), (b, true)] : WebBoundary Λ) true where
  toFun
    | .inl v => v.elim
    | .inr (.inl (_, i)) => .inr (.inr (.inr ⟨i, by fin_cases i <;> rfl⟩))
    | .inr (.inr (.inl _)) => .inr (.inl PUnit.unit)
    | .inr (.inr (.inr p)) => isEmptyElim p
  invFun
    | .inl v => v.1.elim
    | .inr (.inl _) => .inr (.inr (.inl default))
    | .inr (.inr (.inl p)) => isEmptyElim p
    | .inr (.inr (.inr p)) => .inr (.inl (PUnit.unit, p.val))
  left_inv := by
    rintro (v | _ | p | p)
    · exact v.elim
    · rfl
    · simp only [Sum.inr.injEq, Sum.inl.injEq]
      exact Subsingleton.elim _ _
    · exact isEmptyElim p
  right_inv := by
    rintro (v | _ | p | p)
    · exact v.1.elim
    · rfl
    · exact isEmptyElim p
    · rfl

/-- Labels of an upward split. -/
private def splitLabel (a b c : Λ) :
    PEmpty ⊕ PUnit × Fin 2 ⊕ Port ([(c, true)] : WebBoundary Λ) true ⊕
        Port ([(a, true), (b, true)] : WebBoundary Λ) false → Λ
  | .inl v => v.elim
  | .inr (.inl (_, i)) => ([(a, true), (b, true)] : WebBoundary Λ)[i].1
  | .inr (.inr (.inl _)) => c
  | .inr (.inr (.inr p)) => isEmptyElim p

/-- An upward split of a strand labelled `c` into strands labelled `a` and `b`, in this
order. -/
def split {a b c : Λ} (h : a + b = c) : WebWithBoundary Λ [(c, true)] [(a, true), (b, true)] where
  Merge := PEmpty
  Split := PUnit
  Circle := PEmpty
  next := splitNext a b c
  label := splitLabel a b c
  circleLabel := PEmpty.elim
  merge_add v := v.elim
  split_add _ := h
  label_source_up p := by
    rw [Subsingleton.elim p default]
    rfl
  label_target_down p := isEmptyElim p
  label_source_down p := isEmptyElim p
  label_target_up _ := (rfl)

/-! #### Characteristic facts about the elementary webs -/

instance isEmpty_merge_id (s : WebBoundary Λ) : IsEmpty (id s).Merge :=
  inferInstanceAs (IsEmpty PEmpty)
instance isEmpty_split_id (s : WebBoundary Λ) : IsEmpty (id s).Split :=
  inferInstanceAs (IsEmpty PEmpty)
instance isEmpty_circle_id (s : WebBoundary Λ) : IsEmpty (id s).Circle :=
  inferInstanceAs (IsEmpty PEmpty)

instance isEmpty_merge_cup (a : Λ) (b : Bool) : IsEmpty (cup a b).Merge :=
  inferInstanceAs (IsEmpty PEmpty)
instance isEmpty_split_cup (a : Λ) (b : Bool) : IsEmpty (cup a b).Split :=
  inferInstanceAs (IsEmpty PEmpty)
instance isEmpty_circle_cup (a : Λ) (b : Bool) : IsEmpty (cup a b).Circle :=
  inferInstanceAs (IsEmpty PEmpty)

instance isEmpty_merge_cap (a : Λ) (b : Bool) : IsEmpty (cap a b).Merge :=
  inferInstanceAs (IsEmpty PEmpty)
instance isEmpty_split_cap (a : Λ) (b : Bool) : IsEmpty (cap a b).Split :=
  inferInstanceAs (IsEmpty PEmpty)
instance isEmpty_circle_cap (a : Λ) (b : Bool) : IsEmpty (cap a b).Circle :=
  inferInstanceAs (IsEmpty PEmpty)

noncomputable instance instUniqueMergeMerge {a b c : Λ} (h : a + b = c) : Unique (merge h).Merge :=
  inferInstanceAs (Unique PUnit)

noncomputable instance instUniqueSplitSplit {a b c : Λ} (h : a + b = c) : Unique (split h).Split :=
  inferInstanceAs (Unique PUnit)

instance isEmpty_split_merge {a b c : Λ} (h : a + b = c) : IsEmpty (merge h).Split :=
  inferInstanceAs (IsEmpty PEmpty)
instance isEmpty_circle_merge {a b c : Λ} (h : a + b = c) : IsEmpty (merge h).Circle :=
  inferInstanceAs (IsEmpty PEmpty)

instance isEmpty_merge_split {a b c : Λ} (h : a + b = c) : IsEmpty (split h).Merge :=
  inferInstanceAs (IsEmpty PEmpty)
instance isEmpty_circle_split {a b c : Λ} (h : a + b = c) : IsEmpty (split h).Circle :=
  inferInstanceAs (IsEmpty PEmpty)

/-- Identity strands join each upward source position to the same target position. -/
@[simp] theorem id_next_source (p : Port s true) :
    (id s).next (.inr (.inr (.inl p))) = .inr (.inr (.inr p)) := (rfl)

/-- Identity strands join each downward target position to the same source position. -/
@[simp] theorem id_next_target (p : Port s false) :
    (id s).next (.inr (.inr (.inr p))) = .inr (.inr (.inl p)) := (rfl)

/-- The upward identity strand carries its source label. -/
@[simp] theorem id_label_source (p : Port s true) :
    (id s).label (.inr (.inr (.inl p))) = s[p.val].1 := (rfl)

/-- The downward identity strand carries its target label. -/
@[simp] theorem id_label_target (p : Port s false) :
    (id s).label (.inr (.inr (.inr p))) = s[p.val].1 := (rfl)

/-- The outgoing edge of a merge ends at its single target position. -/
@[simp] theorem merge_next_merge {a b c : Λ} (h : a + b = c) (v : (merge h).Merge) :
    (merge h).next (.inl v) = .inr (.inr (.inr default)) := (rfl)

/-- The incoming edges of a merge end at the corresponding vertex slots. -/
@[simp] theorem merge_next_source {a b c : Λ} (h : a + b = c)
    (p : Port ([(a, true), (b, true)] : WebBoundary Λ) true) :
    (merge h).next (.inr (.inr (.inl p))) = .inl (default, p.val) := (rfl)

/-- The outgoing edge of a merge carries the sum label. -/
@[simp] theorem merge_label_merge {a b c : Λ} (h : a + b = c) (v : (merge h).Merge) :
    (merge h).label (.inl v) = c := (rfl)

/-- The incoming edges of a merge carry their source labels. -/
@[simp] theorem merge_label_source {a b c : Λ} (h : a + b = c)
    (p : Port ([(a, true), (b, true)] : WebBoundary Λ) true) :
    (merge h).label (.inr (.inr (.inl p))) =
      ([(a, true), (b, true)] : WebBoundary Λ)[p.val].1 := (rfl)

/-- The outgoing edges of a split end at the corresponding target positions. -/
@[simp] theorem split_next_split {a b c : Λ} (h : a + b = c) (v : (split h).Split)
    (i : Fin 2) :
    (split h).next (.inr (.inl (v, i))) =
      .inr (.inr (.inr ⟨i, by fin_cases i <;> rfl⟩)) := (rfl)

/-- The incoming edge of a split ends at its vertex. -/
@[simp] theorem split_next_source {a b c : Λ} (h : a + b = c)
    (p : Port ([(c, true)] : WebBoundary Λ) true) :
    (split h).next (.inr (.inr (.inl p))) = .inr (.inl default) := (rfl)

/-- The outgoing edges of a split carry their target labels. -/
@[simp] theorem split_label_split {a b c : Λ} (h : a + b = c) (v : (split h).Split)
    (i : Fin 2) :
    (split h).label (.inr (.inl (v, i))) =
      ([(a, true), (b, true)] : WebBoundary Λ)[i].1 := (rfl)

/-- The incoming edge of a split carries the sum label. -/
@[simp] theorem split_label_source {a b c : Λ} (h : a + b = c)
    (p : Port ([(c, true)] : WebBoundary Λ) true) :
    (split h).label (.inr (.inr (.inl p))) = c := (rfl)

/-- The edge of a cup is labelled `a`. -/
@[simp] theorem cup_label (a : Λ) (b : Bool) (x : (cup a b).Tail) : (cup a b).label x = a := (rfl)

/-- The edge of a cup runs from its downward to its upward position. -/
@[simp] theorem cup_next (a : Λ) (b : Bool) (q : Port ([(a, b), (a, !b)] : WebBoundary Λ) false) :
    (cup a b).next (.inr (.inr (.inr q))) = .inr (.inr (.inr (cupPortEquiv a b q))) := (rfl)

/-- The edge of a cap is labelled `a`. -/
@[simp] theorem cap_label (a : Λ) (b : Bool) (x : (cap a b).Tail) : (cap a b).label x = a := (rfl)

/-- The edge of a cap runs from its upward to its downward position. -/
@[simp] theorem cap_next (a : Λ) (b : Bool) (q : Port ([(a, b), (a, !b)] : WebBoundary Λ) true) :
    (cap a b).next (.inr (.inr (.inl q))) = .inr (.inr (.inl ((cupPortEquiv a b).symm q))) :=
  (rfl)

end Elementary

/-! ### Webs without boundary -/

section Closed

variable (W : WebWithBoundary Λ [] [])

/-- The vertex slot of an edge source of a web without boundary. -/
private def tailSlot : W.Tail → (W.Merge ⊕ W.Split) × Fin 3
  | .inl v => (.inl v, 0)
  | .inr (.inl (v, j)) => (.inr v, j.succ)
  | .inr (.inr (.inl p)) => isEmptyElim p
  | .inr (.inr (.inr p)) => isEmptyElim p

/-- The vertex slot of an edge target of a web without boundary. -/
private def headSlot : W.Head → (W.Merge ⊕ W.Split) × Fin 3
  | .inl (v, j) => (.inl v, j.succ)
  | .inr (.inl v) => (.inr v, 0)
  | .inr (.inr (.inl p)) => isEmptyElim p
  | .inr (.inr (.inr p)) => isEmptyElim p

/-- The interval-edge end at each vertex slot, numbered as in `ClosedWeb`: slot zero of a merge
is its outgoing end and slot zero of a split its incoming end. -/
def closedEnds : (W.Merge ⊕ W.Split) × Fin 3 ≃ W.Tail × Bool where
  toFun
    | (.inl v, i) => Fin.cases (.inl v, false) (fun j ↦ (W.next.symm (.inl (v, j)), true)) i
    | (.inr v, i) => Fin.cases (W.next.symm (.inr (.inl v)), true)
        (fun j ↦ (.inr (.inl (v, j)), false)) i
  invFun
    | (x, false) => W.tailSlot x
    | (x, true) => W.headSlot (W.next x)
  left_inv := by
    rintro ⟨v | v, i⟩ <;> refine Fin.cases ?_ (fun j ↦ ?_) i <;>
      simp [tailSlot, headSlot]
  right_inv := by
    rintro ⟨x, _ | _⟩
    · rcases x with v | ⟨v, j⟩ | p | p
      · rfl
      · rfl
      · exact isEmptyElim p
      · exact isEmptyElim p
    · obtain ⟨y, rfl⟩ := W.next.symm.surjective x
      rcases y with ⟨v, j⟩ | v | p | p
      · simp [headSlot]
      · simp [headSlot]
      · exact isEmptyElim p
      · exact isEmptyElim p

@[simp] theorem closedEnds_inl_zero (v : W.Merge) : W.closedEnds (.inl v, 0) = (.inl v, false) :=
  (rfl)

@[simp] theorem closedEnds_inl_one (v : W.Merge) :
    W.closedEnds (.inl v, 1) = (W.next.symm (.inl (v, 0)), true) := (rfl)

@[simp] theorem closedEnds_inl_two (v : W.Merge) :
    W.closedEnds (.inl v, 2) = (W.next.symm (.inl (v, 1)), true) := (rfl)

@[simp] theorem closedEnds_inr_zero (v : W.Split) :
    W.closedEnds (.inr v, 0) = (W.next.symm (.inr (.inl v)), true) := (rfl)

@[simp] theorem closedEnds_inr_one (v : W.Split) :
    W.closedEnds (.inr v, 1) = (.inr (.inl (v, 0)), false) := (rfl)

@[simp] theorem closedEnds_inr_two (v : W.Split) :
    W.closedEnds (.inr v, 2) = (.inr (.inl (v, 1)), false) := (rfl)

/-- A web without boundary is a labelled closed web. Its vertices are the merges and splits,
and its interval edges are recorded by their sources. -/
@[expose] def toClosedWeb : LabeledClosedWeb.{0} Λ where
  Vertex := W.Merge ⊕ W.Split
  Edge := W.Tail
  Circle := W.Circle
  ends := W.closedEnds
  orientation_one := by rintro (v | v) <;> simp
  orientation_two := by rintro (v | v) <;> simp
  edgeLabel := W.label
  circleLabel := W.circleLabel
  isLabeling := ClosedWeb.isLabeling_def.2 fun
    | .inl v => by simpa using W.merge_add v
    | .inr v => by simpa using W.split_add v

instance isEmpty_circle_toClosedWeb [IsEmpty W.Circle] : IsEmpty W.toClosedWeb.Circle :=
  inferInstanceAs (IsEmpty W.Circle)

/-- The vertices of the closed web are the merges and the splits. -/
theorem card_vertex_toClosedWeb :
    Nat.card W.toClosedWeb.Vertex = Nat.card W.Merge + Nat.card W.Split :=
  Nat.card_sum

/-- A web without boundary and without vertices is its set of labelled circles. -/
theorem nonempty_iso_toClosedWeb_circles [IsEmpty W.Merge] [IsEmpty W.Split] :
    Nonempty (W.toClosedWeb.Iso (LabeledClosedWeb.circles W.Circle W.circleLabel)) :=
  have : IsEmpty W.toClosedWeb.Vertex := inferInstanceAs (IsEmpty (W.Merge ⊕ W.Split))
  have : IsEmpty W.toClosedWeb.Edge := inferInstanceAs (IsEmpty W.Tail)
  ⟨{ toIso := W.toClosedWeb.toClosedWeb.circlesIso
     edgeLabel_edge e := isEmptyElim e
     circleLabel_circle _ := by rw [ClosedWeb.circlesIso_circle]; rfl }⟩

end Closed

end WebWithBoundary

end TauCeti
