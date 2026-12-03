/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Data.Fintype.EquivFin
public import TauCeti.KnotTheory.Foam.ClosedWeb.Labeled
import Mathlib.Tactic.FinCases
import TauCeti.Logic.Relation

/-!
# Zero-label erasure of labelled closed webs

In a web labelled by natural numbers, edges of label zero carry no information, and erasing them
gives a web with positive labels only. This file constructs that erasure for labels in any
Dedekind-finite monoid with no nontrivial units, such as `ℕ`; there `a + b = 0` forces `a = 0`
and `b = 0`.

By the ordered vertex rule `a + b = c`, a vertex either has three nonzero labels, or three zero
labels, or exactly one zero label and two equal nonzero labels on the odd end and one other end
(`TauCeti.LabeledClosedWeb.not_isNonzeroVertex_iff`). The erased web keeps the vertices of the
first kind and deletes the others. A vertex of the second kind disappears with its edges. A vertex
`(a, 0, a)` of the third kind becomes a bivalent point once its zero edge is deleted, and is
smoothed: its two nonzero edges, one entering and one leaving, are joined into one edge.

Joining nonzero edges across smoothed vertices is the relation
`TauCeti.LabeledClosedWeb.SmoothStep`, which is both right- and left-unique. Its maximal chains
are the edges and circles of the erased web. A chain that leaves a retained vertex arrives at a
retained vertex (`TauCeti.LabeledClosedWeb.chainEquiv`), and it becomes an interval edge, named
by its first edge. A chain that meets only smoothed vertices closes up, and its class becomes a new
vertex-free circle. Vertex-free circles of nonzero label are kept. The merge/split role and cyclic
order of each retained vertex are unchanged, and labels are constant along chains.

## Main definitions

* `TauCeti.LabeledClosedWeb.IsNonzeroVertex`: the three labels at a vertex are nonzero.
* `TauCeti.LabeledClosedWeb.SmoothStep`: one nonzero edge continues into the next through a
  vertex with a zero label.
* `TauCeti.LabeledClosedWeb.chainEquiv`: matching the first and last edges of maximal chains.
* `TauCeti.LabeledClosedWeb.erase`: the zero-label erasure.
* `TauCeti.LabeledClosedWeb.Iso.erase`: erasure transports labelled web isomorphisms.

## Main results

* `TauCeti.LabeledClosedWeb.exists_reflTransGen_smoothStep_or_transGen` and
  `TauCeti.LabeledClosedWeb.not_transGen_smoothStep_of_reflTransGen`: each nonzero edge lies on
  exactly one kind of chain, from a retained vertex or closed, so erasure loses no nonzero edge.
* `TauCeti.LabeledClosedWeb.chainEnd_erasedEnds`: each slot of a retained vertex holds the chain
  leaving or arriving through the original end in that slot.
* `TauCeti.LabeledClosedWeb.edgeLabel_erase_ne_zero` and
  `TauCeti.LabeledClosedWeb.circleLabel_erase_ne_zero`: the erased web has no zero labels.
* `TauCeti.LabeledClosedWeb.eraseIsoOfNeZero`: a web without zero labels is isomorphic to its
  erasure.
* `TauCeti.LabeledClosedWeb.eraseThetaIso`: erasing the zero edge of the theta web with labels
  `a`, `a`, `0` smooths both vertices and leaves one circle of label `a`.
* `TauCeti.LabeledClosedWeb.eraseThetaZeroIso`: the theta web with all labels zero erases to the
  empty web.

## References

* L.-H. Robert and E. Wagner, *A closed formula for the evaluation of foams*, Quantum Topol. 11
  (2020), Remark 2.13 and Lemma 3.22.
* H. Goertz, L. Marino and P. Wedrich, *Monoidal 2-categories from foam evaluation*,
  arXiv:2602.11120v1, Examples 2.10–2.11.
-/

public section

noncomputable section

namespace TauCeti

namespace LabeledClosedWeb

open Relation

universe u v

variable {Λ : Type*} [AddMonoid Λ] (W : LabeledClosedWeb.{u} Λ)

/-! ### Vertices and the smoothing relation -/

/-- A vertex all of whose three incident edges carry nonzero labels. These are the vertices
retained by zero-label erasure. -/
def IsNonzeroVertex (v : W.Vertex) : Prop := ∀ i, W.edgeLabel (W.ends (v, i)).1 ≠ 0

/-- The nonzero edge `e` continues into the nonzero edge `f` through a vertex with a zero label:
the target of `e` is the source of `f`, and that vertex is smoothed by zero-label erasure. -/
def SmoothStep (e f : W.Edge) : Prop :=
  W.edgeLabel e ≠ 0 ∧ W.edgeLabel f ≠ 0 ∧ W.target e = W.source f ∧
    ¬W.IsNonzeroVertex (W.target e)

/-- The interval edges of a closed chain of the smoothing relation, which erasure turns into a
vertex-free circle. -/
abbrev CyclicEdge : Type u := {e : W.Edge // TransGen W.SmoothStep e e}

variable {W}

theorem isNonzeroVertex_iff {v : W.Vertex} :
    W.IsNonzeroVertex v ↔ ∀ i, W.edgeLabel (W.ends (v, i)).1 ≠ 0 := Iff.rfl

theorem smoothStep_iff {e f : W.Edge} :
    W.SmoothStep e f ↔ W.edgeLabel e ≠ 0 ∧ W.edgeLabel f ≠ 0 ∧ W.target e = W.source f ∧
      ¬W.IsNonzeroVertex (W.target e) := Iff.rfl

/-- The edges at a vertex with nonzero labels have nonzero labels. -/
theorem IsNonzeroVertex.edgeLabel_ne_zero {d : W.End} (h : W.IsNonzeroVertex (W.incident d)) :
    W.edgeLabel d.1 ≠ 0 := by
  obtain ⟨i, hi⟩ := (W.incident_eq_iff d _).1 rfl
  rw [← hi]
  exact h i

/-- An edge leaving a vertex with nonzero labels has nonzero label. -/
theorem IsNonzeroVertex.edgeLabel_ne_zero_of_source {e : W.Edge}
    (h : W.IsNonzeroVertex (W.source e)) : W.edgeLabel e ≠ 0 :=
  IsNonzeroVertex.edgeLabel_ne_zero (d := (e, false)) (by rwa [← ClosedWeb.source_def])

/-- An edge entering a vertex with nonzero labels has nonzero label. -/
theorem IsNonzeroVertex.edgeLabel_ne_zero_of_target {e : W.Edge}
    (h : W.IsNonzeroVertex (W.target e)) : W.edgeLabel e ≠ 0 :=
  IsNonzeroVertex.edgeLabel_ne_zero (d := (e, true)) (by rwa [← ClosedWeb.target_def])

theorem SmoothStep.edgeLabel_ne_zero_left {e f : W.Edge} (h : W.SmoothStep e f) :
    W.edgeLabel e ≠ 0 := h.1

theorem SmoothStep.edgeLabel_ne_zero_right {e f : W.Edge} (h : W.SmoothStep e f) :
    W.edgeLabel f ≠ 0 := h.2.1

/-- No chain continues past a retained vertex. -/
theorem not_smoothStep_of_isNonzeroVertex_target {e : W.Edge}
    (h : W.IsNonzeroVertex (W.target e)) (f : W.Edge) : ¬W.SmoothStep e f :=
  fun hs ↦ hs.2.2.2 h

/-- No chain continues into an edge leaving a retained vertex. -/
theorem not_smoothStep_of_isNonzeroVertex_source {f : W.Edge}
    (h : W.IsNonzeroVertex (W.source f)) (e : W.Edge) : ¬W.SmoothStep e f :=
  fun hs ↦ hs.2.2.2 (hs.2.2.1 ▸ h)

/-- A nonzero edge lies on a closed chain of the smoothing relation only if its vertices are
smoothed. -/
theorem not_transGen_smoothStep_of_isNonzeroVertex_source {e : W.Edge}
    (h : W.IsNonzeroVertex (W.source e)) : ¬TransGen W.SmoothStep e e := fun ht ↦ by
  obtain ⟨d, -, hd⟩ := TransGen.tail'_iff.1 ht
  exact not_smoothStep_of_isNonzeroVertex_source h d hd

variable [IsDedekindFiniteAddMonoid Λ] [Subsingleton (AddUnits Λ)]

/-- **The vertices with a zero label.** A vertex has a zero label exactly when one of its two
non-odd ends has label zero and the other has the label of the odd end. -/
theorem not_isNonzeroVertex_iff {v : W.Vertex} :
    ¬W.IsNonzeroVertex v ↔
      W.edgeLabel (W.ends (v, 1)).1 = 0 ∧
          W.edgeLabel (W.ends (v, 2)).1 = W.edgeLabel (W.ends (v, 0)).1 ∨
        W.edgeLabel (W.ends (v, 2)).1 = 0 ∧
          W.edgeLabel (W.ends (v, 1)).1 = W.edgeLabel (W.ends (v, 0)).1 := by
  have hv := W.isLabeling.add_eq v
  constructor
  · intro h
    simp only [isNonzeroVertex_iff, not_forall, not_not] at h
    obtain ⟨i, hi⟩ := h
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · obtain ⟨h1, h2⟩ := add_eq_zero.1 (hv.trans hi)
      exact Or.inl ⟨h1, h2.trans hi.symm⟩
    · rw [hi, zero_add] at hv
      exact Or.inl ⟨hi, hv⟩
    · rw [hi, add_zero] at hv
      exact Or.inr ⟨hi, hv⟩
  · rintro (⟨h, -⟩ | ⟨h, -⟩) hn
    · exact hn 1 h
    · exact hn 2 h

/-- At a smoothed vertex, two nonzero ends of the same direction coincide. -/
private theorem eq_of_not_isNonzeroVertex {v : W.Vertex} (hv : ¬W.IsNonzeroVertex v)
    {i j : Fin 3} {d d' : W.End} (hi : W.ends (v, i) = d) (hj : W.ends (v, j) = d')
    (h : W.edgeLabel d.1 ≠ 0) (h' : W.edgeLabel d'.1 ≠ 0) (hb : d.2 = d'.2) : d = d' := by
  subst hi hj
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  all_goals rcases not_isNonzeroVertex_iff.1 hv with ⟨h1, -⟩ | ⟨h2, -⟩
  all_goals simp_all

/-- At a smoothed vertex, nonzero ends carry equal labels. -/
private theorem edgeLabel_eq_of_not_isNonzeroVertex {v : W.Vertex} (hv : ¬W.IsNonzeroVertex v)
    {i j : Fin 3} {d d' : W.End} (hi : W.ends (v, i) = d) (hj : W.ends (v, j) = d')
    (h : W.edgeLabel d.1 ≠ 0) (h' : W.edgeLabel d'.1 ≠ 0) : W.edgeLabel d.1 = W.edgeLabel d'.1 := by
  subst hi hj
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  all_goals rcases not_isNonzeroVertex_iff.1 hv with ⟨h1, h2⟩ | ⟨h2, h1⟩
  all_goals simp_all

/-- At a smoothed vertex, each nonzero end is matched by a nonzero end of the other direction. -/
private theorem exists_end_of_not_isNonzeroVertex {v : W.Vertex} (hv : ¬W.IsNonzeroVertex v)
    {i : Fin 3} {d : W.End} (hi : W.ends (v, i) = d) (h : W.edgeLabel d.1 ≠ 0) :
    ∃ j, W.edgeLabel (W.ends (v, j)).1 ≠ 0 ∧ (W.ends (v, j)).2 = !d.2 := by
  subst hi
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  all_goals rcases not_isNonzeroVertex_iff.1 hv with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact ⟨2, by rwa [h2], by simp⟩
  · exact ⟨1, by rwa [h1], by simp⟩
  · exact absurd h1 h
  · exact ⟨0, by rwa [← h1], by simp⟩
  · exact ⟨0, by rwa [← h2], by simp⟩
  · exact absurd h2 h

/-- A chain continues in at most one way. -/
theorem rightUnique_smoothStep : Relator.RightUnique W.SmoothStep := by
  intro e f f' hf hf'
  obtain ⟨i, hi⟩ := (W.incident_eq_iff (f, false) (W.target e)).1
    (by rw [← ClosedWeb.source_def, hf.2.2.1])
  obtain ⟨j, hj⟩ := (W.incident_eq_iff (f', false) (W.target e)).1
    (by rw [← ClosedWeb.source_def, hf'.2.2.1])
  exact congrArg Prod.fst (eq_of_not_isNonzeroVertex hf.2.2.2 hi hj hf.2.1 hf'.2.1 rfl)

/-- A chain arrives at an edge in at most one way. -/
theorem leftUnique_smoothStep : Relator.LeftUnique W.SmoothStep := by
  intro e e' f he he'
  obtain ⟨i, hi⟩ := (W.incident_eq_iff (e, true) (W.target e)).1
    (by rw [← ClosedWeb.target_def])
  obtain ⟨j, hj⟩ := (W.incident_eq_iff (e', true) (W.target e)).1
    (by rw [← ClosedWeb.target_def, he.2.2.1, he'.2.2.1])
  exact congrArg Prod.fst (eq_of_not_isNonzeroVertex he.2.2.2 hi hj he.1 he'.1 rfl)

/-- Labels are constant along a chain. -/
theorem SmoothStep.edgeLabel_eq {e f : W.Edge} (h : W.SmoothStep e f) :
    W.edgeLabel e = W.edgeLabel f := by
  obtain ⟨i, hi⟩ := (W.incident_eq_iff (e, true) (W.target e)).1
    (by rw [← ClosedWeb.target_def])
  obtain ⟨j, hj⟩ := (W.incident_eq_iff (f, false) (W.target e)).1
    (by rw [← ClosedWeb.source_def, h.2.2.1])
  exact edgeLabel_eq_of_not_isNonzeroVertex h.2.2.2 hi hj h.1 h.2.1

/-- Labels are constant along chains of any length. -/
theorem edgeLabel_eq_of_reflTransGen {e f : W.Edge} (h : ReflTransGen W.SmoothStep e f) :
    W.edgeLabel e = W.edgeLabel f := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans hs.edgeLabel_eq

/-- A nonzero edge entering a smoothed vertex continues through it. -/
theorem exists_smoothStep_of_not_isNonzeroVertex_target {e : W.Edge} (h : W.edgeLabel e ≠ 0)
    (hv : ¬W.IsNonzeroVertex (W.target e)) : ∃ f, W.SmoothStep e f := by
  obtain ⟨i, hi⟩ := (W.incident_eq_iff (e, true) (W.target e)).1
    (by rw [← ClosedWeb.target_def])
  obtain ⟨j, hj, hb⟩ := exists_end_of_not_isNonzeroVertex hv hi h
  refine ⟨(W.ends (W.target e, j)).1, h, hj, ?_, hv⟩
  have hd : W.ends (W.target e, j) = ((W.ends (W.target e, j)).1, false) := Prod.ext rfl hb
  rw [ClosedWeb.source_def, ← hd, ClosedWeb.incident_ends]

/-- A nonzero edge leaving a smoothed vertex is continued from an edge entering it. -/
theorem exists_smoothStep_of_not_isNonzeroVertex_source {f : W.Edge} (h : W.edgeLabel f ≠ 0)
    (hv : ¬W.IsNonzeroVertex (W.source f)) : ∃ e, W.SmoothStep e f := by
  obtain ⟨i, hi⟩ := (W.incident_eq_iff (f, false) (W.source f)).1
    (by rw [← ClosedWeb.source_def])
  obtain ⟨j, hj, hb⟩ := exists_end_of_not_isNonzeroVertex hv hi h
  have hd : W.ends (W.source f, j) = ((W.ends (W.source f, j)).1, true) := Prod.ext rfl hb
  have ht : W.target (W.ends (W.source f, j)).1 = W.source f := by
    rw [ClosedWeb.target_def, ← hd, ClosedWeb.incident_ends]
  exact ⟨(W.ends (W.source f, j)).1, hj, h, ht, by rw [ht]; exact hv⟩

/-! ### Maximal chains between retained vertices -/

/-- Some chain from an edge leaving a retained vertex arrives at a retained vertex. -/
private theorem exists_chain_target (s : {e : W.Edge // W.IsNonzeroVertex (W.source e)}) :
    ∃ t : {e : W.Edge // W.IsNonzeroVertex (W.target e)}, ReflTransGen W.SmoothStep s t := by
  obtain ⟨t, hst, ht⟩ := exists_reflTransGen_forall_not_rel leftUnique_smoothStep
    (not_smoothStep_of_isNonzeroVertex_source s.property)
  refine ⟨⟨t, by_contra fun hv ↦ ?_⟩, hst⟩
  have h0 : W.edgeLabel t ≠ 0 :=
    edgeLabel_eq_of_reflTransGen hst ▸ IsNonzeroVertex.edgeLabel_ne_zero_of_source s.property
  obtain ⟨f, hf⟩ := exists_smoothStep_of_not_isNonzeroVertex_target h0 hv
  exact ht f hf

/-- Some chain arriving at an edge entering a retained vertex leaves a retained vertex. -/
private theorem exists_chain_source (t : {e : W.Edge // W.IsNonzeroVertex (W.target e)}) :
    ∃ s : {e : W.Edge // W.IsNonzeroVertex (W.source e)}, ReflTransGen W.SmoothStep s t := by
  have hl : Relator.LeftUnique (Function.swap W.SmoothStep) :=
    fun _ _ _ h h' ↦ rightUnique_smoothStep h h'
  obtain ⟨s, hts, hs⟩ := exists_reflTransGen_forall_not_rel hl
    (fun f hf ↦ not_smoothStep_of_isNonzeroVertex_target t.property f hf)
  refine ⟨⟨s, by_contra fun hv ↦ ?_⟩, reflTransGen_swap.1 hts⟩
  have h0 : W.edgeLabel s ≠ 0 :=
    (edgeLabel_eq_of_reflTransGen (reflTransGen_swap.1 hts)).symm ▸
      IsNonzeroVertex.edgeLabel_ne_zero_of_target t.property
  obtain ⟨e, he⟩ := exists_smoothStep_of_not_isNonzeroVertex_source h0 hv
  exact hs e he

/-- A chain from an edge leaving a retained vertex arrives at a retained vertex at most once. -/
private theorem chain_target_unique {s : W.Edge}
    {t t' : {e : W.Edge // W.IsNonzeroVertex (W.target e)}}
    (ht : ReflTransGen W.SmoothStep s t) (ht' : ReflTransGen W.SmoothStep s t') : t = t' :=
  Subtype.ext <| ht.eq_of_forall_not_rel rightUnique_smoothStep ht'
    (not_smoothStep_of_isNonzeroVertex_target t.property)
    (not_smoothStep_of_isNonzeroVertex_target t'.property)

/-- A chain arriving at an edge entering a retained vertex leaves a retained vertex at most once. -/
private theorem chain_source_unique {t : W.Edge}
    {s s' : {e : W.Edge // W.IsNonzeroVertex (W.source e)}}
    (hs : ReflTransGen W.SmoothStep s t) (hs' : ReflTransGen W.SmoothStep s' t) : s = s' :=
  have hr : Relator.RightUnique (Function.swap W.SmoothStep) :=
    fun _ _ _ h h' ↦ leftUnique_smoothStep h h'
  Subtype.ext <| ReflTransGen.eq_of_forall_not_rel hr (reflTransGen_swap.2 hs)
    (reflTransGen_swap.2 hs') (fun e he ↦ not_smoothStep_of_isNonzeroVertex_source s.property e he)
    (fun e he ↦ not_smoothStep_of_isNonzeroVertex_source s'.property e he)

variable (W) in
/-- **Maximal chains between retained vertices.** Following the smoothing relation from an edge
leaving a retained vertex arrives at an edge entering a retained vertex; this matches the first
and last edges of the maximal chains that become the interval edges of the erased web. -/
def chainEquiv :
    {e : W.Edge // W.IsNonzeroVertex (W.source e)} ≃ {e : W.Edge // W.IsNonzeroVertex (W.target e)}
    where
  toFun s := (exists_chain_target s).choose
  invFun t := (exists_chain_source t).choose
  left_inv s := (chain_source_unique (exists_chain_source _).choose_spec
    (exists_chain_target s).choose_spec)
  right_inv t := chain_target_unique (exists_chain_target _).choose_spec
    (exists_chain_source t).choose_spec

/-- The last edge of the chain from `s` is the edge entering a retained vertex reached from `s`. -/
theorem chainEquiv_apply_eq_iff {s : {e : W.Edge // W.IsNonzeroVertex (W.source e)}}
    {t : {e : W.Edge // W.IsNonzeroVertex (W.target e)}} :
    W.chainEquiv s = t ↔ ReflTransGen W.SmoothStep s t :=
  ⟨fun h ↦ h ▸ (exists_chain_target s).choose_spec,
    fun h ↦ chain_target_unique (exists_chain_target s).choose_spec h⟩

theorem reflTransGen_chainEquiv (s : {e : W.Edge // W.IsNonzeroVertex (W.source e)}) :
    ReflTransGen W.SmoothStep s (W.chainEquiv s) :=
  chainEquiv_apply_eq_iff.1 rfl

/-- The first edge of the chain to `t` is the edge leaving a retained vertex that reaches `t`. -/
theorem chainEquiv_symm_apply_eq_iff {s : {e : W.Edge // W.IsNonzeroVertex (W.source e)}}
    {t : {e : W.Edge // W.IsNonzeroVertex (W.target e)}} :
    W.chainEquiv.symm t = s ↔ ReflTransGen W.SmoothStep s t := by
  rw [Equiv.symm_apply_eq, eq_comm, chainEquiv_apply_eq_iff]

/-- An edge between two retained vertices is a chain by itself. -/
theorem coe_chainEquiv_of_isNonzeroVertex_target
    {s : {e : W.Edge // W.IsNonzeroVertex (W.source e)}} (h : W.IsNonzeroVertex (W.target s)) :
    (W.chainEquiv s : W.Edge) = s :=
  congrArg Subtype.val (chainEquiv_apply_eq_iff (s := s) (t := ⟨s, h⟩).2 .refl)

theorem edgeLabel_chainEquiv (s : {e : W.Edge // W.IsNonzeroVertex (W.source e)}) :
    W.edgeLabel (W.chainEquiv s) = W.edgeLabel s :=
  (edgeLabel_eq_of_reflTransGen (reflTransGen_chainEquiv s)).symm

/-- **Every nonzero edge lies on a chain.** A nonzero edge is reached by a chain from an edge
leaving a retained vertex, or lies on a closed chain. Erasure therefore loses no nonzero edge. -/
theorem exists_reflTransGen_smoothStep_or_transGen {e : W.Edge} (h : W.edgeLabel e ≠ 0) :
    (∃ s : {e : W.Edge // W.IsNonzeroVertex (W.source e)}, ReflTransGen W.SmoothStep s e) ∨
      TransGen W.SmoothStep e e := by
  have hl : Relator.LeftUnique (Function.swap W.SmoothStep) :=
    fun _ _ _ h h' ↦ rightUnique_smoothStep h h'
  refine (exists_reflTransGen_forall_not_rel_or_transGen hl e).imp (fun hs ↦ ?_) transGen_swap.1
  obtain ⟨s, hes, hs⟩ := hs
  have hse := reflTransGen_swap.1 hes
  refine ⟨⟨s, by_contra fun hv ↦ ?_⟩, hse⟩
  have h0 : W.edgeLabel s ≠ 0 := by rwa [edgeLabel_eq_of_reflTransGen hse]
  obtain ⟨d, hd⟩ := exists_smoothStep_of_not_isNonzeroVertex_source h0 hv
  exact hs d hd

/-- **No edge lies on both kinds of chain.** An edge reached by a chain from an edge leaving a
retained vertex does not lie on a closed chain. -/
theorem not_transGen_smoothStep_of_reflTransGen {s : {e : W.Edge // W.IsNonzeroVertex (W.source e)}}
    {e : W.Edge} (h : ReflTransGen W.SmoothStep s e) : ¬TransGen W.SmoothStep e e := fun he ↦
  not_transGen_smoothStep_of_isNonzeroVertex_source s.property
    (h.transGen_self leftUnique_smoothStep he)

/-! ### The erased web -/

variable (W)

/-- The ends at retained vertices: source ends of first edges and target ends of last edges. -/
private def retainedEndEquiv : {d : W.End // W.IsNonzeroVertex (W.incident d)} ≃
    {e : W.Edge // W.IsNonzeroVertex (W.source e)} ⊕
      {e : W.Edge // W.IsNonzeroVertex (W.target e)} where
  toFun d := if h : d.val.2 then
      .inr ⟨d.val.1, by rw [ClosedWeb.target_def, ← h]; exact d.property⟩
    else .inl ⟨d.val.1, by
      rw [ClosedWeb.source_def, ← Bool.eq_false_iff.2 h]; exact d.property⟩
  invFun := Sum.elim (fun s ↦ ⟨(s.val, false), by rw [← ClosedWeb.source_def]; exact s.property⟩)
    (fun t ↦ ⟨(t.val, true), by rw [← ClosedWeb.target_def]; exact t.property⟩)
  left_inv := by rintro ⟨⟨e, _ | _⟩, h⟩ <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

/-- The local slots of the erased web: each end at a retained vertex is the source end of the
first edge, or the target end of the last edge, of a maximal chain. -/
def erasedEnds : {v // W.IsNonzeroVertex v} × Fin 3 ≃
    {e : W.Edge // W.IsNonzeroVertex (W.source e)} × Bool :=
  Equiv.prodSubtypeFstEquivSubtypeProd.symm.trans <|
    (W.ends.subtypeEquiv fun x ↦ by rw [W.incident_ends x.1 x.2]).trans <|
      W.retainedEndEquiv.trans <| (Equiv.sumCongr (Equiv.refl _) W.chainEquiv.symm).trans <|
        (Equiv.boolProdEquivSum _).symm.trans (Equiv.prodComm _ _)

/-- The end of the original web at which the chain named by `p.1` leaves (`p.2 = false`) or
arrives (`p.2 = true`): the source end of its first edge or the target end of its last edge. -/
def chainEnd (p : {e : W.Edge // W.IsNonzeroVertex (W.source e)} × Bool) : W.End :=
  (if p.2 then (W.chainEquiv p.1 : W.Edge) else p.1, p.2)

@[simp] theorem chainEnd_false (s : {e : W.Edge // W.IsNonzeroVertex (W.source e)}) :
    W.chainEnd (s, false) = ((s : W.Edge), false) := (rfl)

@[simp] theorem chainEnd_true (s : {e : W.Edge // W.IsNonzeroVertex (W.source e)}) :
    W.chainEnd (s, true) = ((W.chainEquiv s : W.Edge), true) := (rfl)

theorem chainEnd_injective : Function.Injective W.chainEnd := by
  rintro ⟨s, _ | _⟩ ⟨s', _ | _⟩ h <;> simp only [chainEnd_false, chainEnd_true, Prod.mk.injEq,
    Bool.false_eq_true, Bool.true_eq_false, and_false, and_true] at h
  · exact congrArg (·, false) (Subtype.ext h)
  · exact congrArg (·, true) (W.chainEquiv.injective (Subtype.ext h))

theorem edgeLabel_chainEnd (p : {e : W.Edge // W.IsNonzeroVertex (W.source e)} × Bool) :
    W.edgeLabel (W.chainEnd p).1 = W.edgeLabel p.1 := by
  rcases p with ⟨s, _ | _⟩
  · rfl
  · exact edgeLabel_chainEquiv s

/-- **The local slots of the erased web.** At a retained vertex, each slot holds the chain leaving
or arriving through the original end in that slot. -/
@[simp] theorem chainEnd_erasedEnds (x : {v // W.IsNonzeroVertex v} × Fin 3) :
    W.chainEnd (W.erasedEnds x) = W.ends (x.1.val, x.2) := by
  rcases x with ⟨⟨v, hv⟩, i⟩
  rcases h : W.ends (v, i) with ⟨e, _ | _⟩ <;>
    simp [erasedEnds, retainedEndEquiv, Equiv.prodSubtypeFstEquivSubtypeProd, h]

theorem snd_erasedEnds (x : {v // W.IsNonzeroVertex v} × Fin 3) :
    (W.erasedEnds x).2 = (W.ends (x.1.val, x.2)).2 :=
  congrArg Prod.snd (W.chainEnd_erasedEnds x)

/-- Each slot of the erased web carries the label of the original end in that slot. -/
theorem edgeLabel_erasedEnds (x : {v // W.IsNonzeroVertex v} × Fin 3) :
    W.edgeLabel (W.erasedEnds x).1 = W.edgeLabel (W.ends (x.1.val, x.2)).1 := by
  rw [← edgeLabel_chainEnd, chainEnd_erasedEnds]

/-- **Zero-label erasure.** Delete the edges and circles of label zero and the vertices with a
zero label, smoothing each bivalent point `(a, 0, a)` by joining its two edges of label `a`.
Maximal chains between retained vertices become interval edges, named by their first edge, and
closed chains become vertex-free circles. -/
abbrev erase : LabeledClosedWeb.{u} Λ where
  Vertex := {v // W.IsNonzeroVertex v}
  Edge := {e : W.Edge // W.IsNonzeroVertex (W.source e)}
  Circle := {c : W.Circle // W.circleLabel c ≠ 0} ⊕ Quot (fun e f : W.CyclicEdge ↦ W.SmoothStep e f)
  ends := W.erasedEnds
  orientation_one v := by simp [snd_erasedEnds]
  orientation_two v := by simp [snd_erasedEnds]
  edgeLabel e := W.edgeLabel e
  circleLabel := Sum.elim (fun c ↦ W.circleLabel c) <|
    Quot.lift (fun e ↦ W.edgeLabel e) fun _ _ h ↦ SmoothStep.edgeLabel_eq h
  isLabeling := ClosedWeb.isLabeling_def.2 fun v ↦ by
    have h := W.isLabeling.add_eq v.val
    simpa only [edgeLabel_erasedEnds] using h

theorem ends_erase : W.erase.ends = W.erasedEnds := (rfl)

/-- An interval edge of the erased web has the label of its first edge, and of all its edges. -/
@[simp] theorem edgeLabel_erase (e : W.erase.Edge) : W.erase.edgeLabel e = W.edgeLabel e.val :=
  (rfl)

/-- A retained circle keeps its label. -/
@[simp] theorem circleLabel_erase_inl (c : {c : W.Circle // W.circleLabel c ≠ 0}) :
    W.erase.circleLabel (.inl c) = W.circleLabel c.val := (rfl)

/-- A closed chain becomes a circle with the common label of its edges. -/
@[simp] theorem circleLabel_erase_inr_mk (e : W.CyclicEdge) :
    W.erase.circleLabel (.inr (Quot.mk _ e)) = W.edgeLabel e.val := (rfl)

/-- The erased web has no edge of label zero. -/
theorem edgeLabel_erase_ne_zero (e : W.erase.Edge) : W.erase.edgeLabel e ≠ 0 :=
  IsNonzeroVertex.edgeLabel_ne_zero_of_source (W := W) e.property

/-- The erased web has no circle of label zero. -/
theorem circleLabel_erase_ne_zero (c : W.erase.Circle) : W.erase.circleLabel c ≠ 0 := by
  rcases c with c | c
  · exact c.property
  · induction c using Quot.ind with
    | mk e =>
      obtain ⟨f, -, hf⟩ := TransGen.tail'_iff.1 e.property
      exact hf.edgeLabel_ne_zero_right

/-- **Erasure fixes webs without zero labels.** -/
def eraseIsoOfNeZero (he : ∀ e, W.edgeLabel e ≠ 0) (hc : ∀ c, W.circleLabel c ≠ 0) :
    W.erase.Iso W :=
  have hv : ∀ v, W.IsNonzeroVertex v := fun v i ↦ he _
  have hs : ∀ e, W.IsNonzeroVertex (W.source e) := fun e ↦ hv _
  have : IsEmpty W.CyclicEdge :=
    ⟨fun e ↦ not_transGen_smoothStep_of_isNonzeroVertex_source (hs e.val) e.property⟩
  { vertex := Equiv.subtypeUnivEquiv hv
    edge := Equiv.subtypeUnivEquiv hs
    circle := (Equiv.sumCongr (Equiv.subtypeUnivEquiv hc) (Equiv.equivEmpty _)).trans
      (Equiv.sumEmpty _ _)
    map_ends x := by
      have h := W.chainEnd_erasedEnds x
      dsimp only
      rcases hp : W.erasedEnds x with ⟨s, _ | _⟩ <;> rw [hp] at h
      · exact h.symm
      · rw [chainEnd_true, coe_chainEquiv_of_isNonzeroVertex_target (hv _)] at h
        exact h.symm
    edgeLabel_edge _ := rfl
    circleLabel_circle c := by
      rcases c with c | c
      · rfl
      · exact isEmptyElim c }

/-- Erasing zero labels twice is the same as erasing them once. -/
def eraseEraseIso : W.erase.erase.Iso W.erase :=
  W.erase.eraseIsoOfNeZero W.edgeLabel_erase_ne_zero W.circleLabel_erase_ne_zero

/-! ### Transport along isomorphisms -/

namespace Iso

variable {W} {V : LabeledClosedWeb.{v} Λ} (f : W.Iso V)

omit [IsDedekindFiniteAddMonoid Λ] [Subsingleton (AddUnits Λ)] in
/-- Isomorphisms preserve retained vertices. -/
@[simp] theorem isNonzeroVertex_vertex_iff (v : W.Vertex) :
    V.IsNonzeroVertex (f.vertex v) ↔ W.IsNonzeroVertex v := by
  simp [isNonzeroVertex_iff]

omit [IsDedekindFiniteAddMonoid Λ] [Subsingleton (AddUnits Λ)] in
/-- Isomorphisms preserve the smoothing relation. -/
@[simp] theorem smoothStep_edge_iff (e e' : W.Edge) :
    V.SmoothStep (f.edge e) (f.edge e') ↔ W.SmoothStep e e' := by
  simp [smoothStep_iff]

omit [IsDedekindFiniteAddMonoid Λ] [Subsingleton (AddUnits Λ)] in
/-- Isomorphisms preserve closed chains. -/
theorem transGen_smoothStep_edge_iff (e : W.Edge) :
    TransGen V.SmoothStep (f.edge e) (f.edge e) ↔ TransGen W.SmoothStep e e := by
  refine ⟨fun h ↦ ?_, fun h ↦ TransGen.lift f.edge (fun a b ↦ (f.smoothStep_edge_iff a b).2) _ _ h⟩
  have h' := TransGen.lift f.symm.edge (fun a b ↦ (f.symm.smoothStep_edge_iff a b).2) _ _ h
  simpa [Function.onFun] using h'

/-- Isomorphisms commute with matching first and last edges of chains. -/
theorem coe_chainEquiv_edge (s : {e : W.Edge // W.IsNonzeroVertex (W.source e)}) :
    (V.chainEquiv ⟨f.edge s, by simpa using s.property⟩ : V.Edge) =
      f.edge (W.chainEquiv s) := by
  have h := ReflTransGen.lift f.edge (fun a b ↦ (f.smoothStep_edge_iff a b).2) _ _
    (reflTransGen_chainEquiv s)
  exact congrArg Subtype.val
    (chainEquiv_apply_eq_iff (t := ⟨f.edge (W.chainEquiv s), by simpa using
      (W.chainEquiv s).property⟩).2 h)

/-- The edge transport of `Iso.erase`. -/
private def eraseEdge :
    {e : W.Edge // W.IsNonzeroVertex (W.source e)} ≃
      {e : V.Edge // V.IsNonzeroVertex (V.source e)} :=
  f.edge.subtypeEquiv fun e ↦ by simp

private theorem chainEnd_eraseEdge (p : {e : W.Edge // W.IsNonzeroVertex (W.source e)} × Bool) :
    V.chainEnd (f.eraseEdge p.1, p.2) = (f.edge (W.chainEnd p).1, p.2) := by
  rcases p with ⟨s, _ | _⟩
  · rfl
  · exact congrArg (·, true) (f.coe_chainEquiv_edge s)

/-- **Erasure transports isomorphisms.** An isomorphism of labelled webs induces an isomorphism
of their zero-label erasures. -/
def erase : W.erase.Iso V.erase where
  vertex := f.vertex.subtypeEquiv fun v ↦ (f.isNonzeroVertex_vertex_iff v).symm
  edge := f.eraseEdge
  circle := Equiv.sumCongr (f.circle.subtypeEquiv fun c ↦ by simp)
    (Quot.congr (f.edge.subtypeEquiv fun e ↦ (f.transGen_smoothStep_edge_iff e).symm)
      fun a b ↦ (f.smoothStep_edge_iff a b).symm)
  map_ends x := by
    apply V.chainEnd_injective
    rw [chainEnd_erasedEnds, chainEnd_eraseEdge, chainEnd_erasedEnds, snd_erasedEnds]
    exact f.map_ends_apply x.1.val x.2
  edgeLabel_edge e := f.edgeLabel_edge e.val
  circleLabel_circle c := by
    rcases c with c | c
    · exact f.circleLabel_circle c.val
    · induction c using Quot.ind with
      | mk e => exact f.edgeLabel_edge e.val


/-- The vertex map of `Iso.erase` is the vertex map of `f` on retained vertices. -/
@[simp] theorem coe_erase_vertex (v : W.erase.Vertex) :
    (f.erase.vertex v : V.Vertex) = f.vertex v := (rfl)

/-- The edge map of `Iso.erase` is the edge map of `f` on first edges of chains. -/
@[simp] theorem coe_erase_edge (e : W.erase.Edge) : (f.erase.edge e : V.Edge) = f.edge e := (rfl)

end Iso

/-! ### The theta web -/

omit [IsDedekindFiniteAddMonoid Λ] [Subsingleton (AddUnits Λ)] in
/-- Every vertex of a theta web with a zero label on edge two is smoothed or deleted. -/
private theorem not_isNonzeroVertex_theta (a b : Λ) (v : Bool) :
    ¬(theta a 0 : LabeledClosedWeb Λ).IsNonzeroVertex v ∧
      ¬(theta 0 b : LabeledClosedWeb Λ).IsNonzeroVertex v := by
  constructor <;> rw [isNonzeroVertex_iff, not_forall]
  · exact ⟨2, by simp⟩
  · exact ⟨1, by simp⟩

/-- **Smoothing the theta web.** Erasing the zero edge of the theta web with labels `a`, `a`
and `0` smooths both of its vertices, joining the two edges of label `a` into one circle. -/
def eraseThetaIso {a : Λ} (ha : a ≠ 0) :
    (theta a 0 : LabeledClosedWeb Λ).erase.Iso (circle a : LabeledClosedWeb.{0} Λ) :=
  have hv (v : Bool) := (not_isNonzeroVertex_theta a a v).1
  have hstep : (theta a 0 : LabeledClosedWeb Λ).SmoothStep 0 1 ∧
      (theta a 0 : LabeledClosedWeb Λ).SmoothStep 1 0 :=
    ⟨⟨by simpa using ha, by simpa using ha, by simp, by simpa using hv true⟩,
      ⟨by simpa using ha, by simpa using ha, by simp, by simpa using hv false⟩⟩
  have h0 : TransGen (theta a 0 : LabeledClosedWeb Λ).SmoothStep 0 0 :=
    .tail (.single hstep.1) hstep.2
  have hcyc (e : (theta a 0 : LabeledClosedWeb Λ).CyclicEdge) :
      e.val = 0 ∨ e.val = 1 := by
    obtain ⟨e, he⟩ := e
    obtain ⟨d, -, hd⟩ := TransGen.tail'_iff.1 he
    have h2 := hd.edgeLabel_ne_zero_right
    revert h2
    fin_cases e <;> simp
  have : IsEmpty {v // (theta a 0 : LabeledClosedWeb Λ).IsNonzeroVertex v} :=
    ⟨fun v ↦ hv v.val v.property⟩
  have : IsEmpty {e // (theta a 0 : LabeledClosedWeb Λ).IsNonzeroVertex
      ((theta a 0 : LabeledClosedWeb Λ).source e)} :=
    ⟨fun e ↦ hv _ e.property⟩
  { vertex := Equiv.equivOfIsEmpty _ _
    edge := Equiv.equivOfIsEmpty _ _
    circle := (Equiv.sumCongr (Equiv.equivOfIsEmpty _ PEmpty.{1})
      { toFun _ := PUnit.unit
        invFun _ := Quot.mk _ ⟨0, h0⟩
        left_inv q := by
          induction q using Quot.ind with
          | mk e =>
            rcases hcyc e with h | h
            · exact congrArg _ (Subtype.ext h.symm)
            · exact Quot.sound (h ▸ hstep.1)
        right_inv _ := rfl }).trans (Equiv.emptySum _ _)
    map_ends x := isEmptyElim x.1
    edgeLabel_edge e := isEmptyElim e
    circleLabel_circle c := by
      rcases c with c | c
      · exact isEmptyElim c
      · induction c using Quot.ind with
        | mk e =>
          rw [circleLabel_erase_inr_mk]
          rcases hcyc e with h | h <;> simp [h] }

/-- **An all-zero component disappears.** The theta web with every label zero erases to the empty
web. -/
def eraseThetaZeroIso :
    (theta 0 0 : LabeledClosedWeb Λ).erase.Iso (empty : LabeledClosedWeb.{0} Λ) :=
  have hv (v : Bool) := (not_isNonzeroVertex_theta (0 : Λ) 0 v).1
  have : IsEmpty {v // (theta 0 0 : LabeledClosedWeb Λ).IsNonzeroVertex v} :=
    ⟨fun v ↦ hv v.val v.property⟩
  have : IsEmpty {e // (theta 0 0 : LabeledClosedWeb Λ).IsNonzeroVertex
      ((theta 0 0 : LabeledClosedWeb Λ).source e)} :=
    ⟨fun e ↦ hv _ e.property⟩
  have : IsEmpty (theta 0 0 : LabeledClosedWeb Λ).CyclicEdge := ⟨fun ⟨e, he⟩ ↦ by
    obtain ⟨d, -, hd⟩ := TransGen.tail'_iff.1 he
    have h2 := hd.edgeLabel_ne_zero_right
    revert h2
    fin_cases e <;> simp⟩
  { vertex := Equiv.equivOfIsEmpty _ _
    edge := Equiv.equivOfIsEmpty _ _
    circle := Equiv.equivOfIsEmpty _ _
    map_ends x := isEmptyElim x.1
    edgeLabel_edge e := isEmptyElim e
    circleLabel_circle c := isEmptyElim c }

end LabeledClosedWeb

end TauCeti
