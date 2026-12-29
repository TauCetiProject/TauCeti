/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Paths
public import TauCeti.Combinatorics.SimpleGraph.Walk.Chord
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Induced paths and holes

An *induced path* (`SimpleGraph.Walk.IsInducedPath`) is a path whose vertices are adjacent in the
graph only when they are consecutive on the path, that is, a chordless path. A *hole*
(`SimpleGraph.Walk.IsHole`) is a chordless cycle of length at least four. The statements use the
interior `SimpleGraph.Walk.interior` of a walk, the set of its vertices other than its two ends.

The main result is the closing-up lemma: two internally disjoint induced paths between the same
two distinct nonadjacent vertices, with no edge between the two interiors, form a hole.
Its special case with a path of length two says that a vertex outside an induced path of length at
least two, adjacent to both ends and to no interior vertex, closes the path up into a hole. These
are the tools by which parity arguments in perfect graph theory produce odd holes. Existence of
induced paths is `SimpleGraph.Reachable.exists_isPath_isChordless`, and, inside a set of vertices,
`SimpleGraph.Walk.exists_isPath_isChordless_of_forall_mem_support`.

## Main definitions

* `SimpleGraph.Walk.IsInducedPath p`: `p` is a chordless path.
* `SimpleGraph.Walk.IsHole c`: `c` is a chordless cycle of length at least four.

## Main results

* `SimpleGraph.Walk.IsInducedPath.of_isSubwalk`, `SimpleGraph.Walk.IsInducedPath.reverse`,
  `SimpleGraph.Walk.isInducedPath_map_iff`, `SimpleGraph.Walk.isInducedPath_induce_iff`: segments
  and reverses of induced paths are induced paths, and induced paths are preserved and reflected
  by graph embeddings, in particular by passing to and from induced subgraphs.
* `SimpleGraph.Walk.IsInducedPath.concat`: extending an induced path by an edge to a new vertex
  with no other neighbour on the path gives an induced path.
* `SimpleGraph.Walk.IsInducedPath.isHole_append_reverse`: the closing-up lemma.
* `SimpleGraph.Walk.IsInducedPath.isHole_concat_concat`: a vertex adjacent to both ends of an
  induced path of length at least two and to no interior vertex closes it up into a hole.
* `SimpleGraph.Walk.IsHole.reverse`, `SimpleGraph.Walk.isHole_map_iff`,
  `SimpleGraph.Walk.isHole_induce_iff`: holes are preserved by reversal and are preserved and
  reflected by graph embeddings and by passing to and from induced subgraphs.
* `SimpleGraph.Walk.IsHole.cycleGraph_isIndContained`: a hole of length `n` is an induced copy of
  `cycleGraph n`.

## References

* M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*,
  Annals of Mathematics 164 (2006), 51–229.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {u v w x : V}

namespace Walk

/-! ### Induced paths -/

/-- A walk is an *induced path* if it is a path and it is chordless: two of its vertices are
adjacent only when they are consecutive on it. -/
structure IsInducedPath (p : G.Walk u v) : Prop where
  /-- An induced path is a path. -/
  isPath : p.IsPath
  /-- An induced path is chordless. -/
  isChordless : p.IsChordless

theorem isInducedPath_iff {p : G.Walk u v} : p.IsInducedPath ↔ p.IsPath ∧ p.IsChordless :=
  ⟨fun h ↦ ⟨h.isPath, h.isChordless⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A walk is an induced path exactly when it is a path whose subgraph is induced. -/
theorem isInducedPath_iff_isInduced {p : G.Walk u v} :
    p.IsInducedPath ↔ p.IsPath ∧ p.toSubgraph.IsInduced := by
  rw [isInducedPath_iff, isInduced_toSubgraph]

@[simp]
theorem IsInducedPath.nil : (nil : G.Walk u u).IsInducedPath :=
  ⟨.nil, by simp [isChordless_iff_forall_mem_edges]⟩

theorem _root_.SimpleGraph.Adj.isInducedPath_toWalk (h : G.Adj u v) : h.toWalk.IsInducedPath :=
  ⟨h.isPath_toWalk, h.isChordless_toWalk⟩

theorem IsInducedPath.reverse {p : G.Walk u v} (hp : p.IsInducedPath) :
    p.reverse.IsInducedPath :=
  ⟨hp.isPath.reverse, hp.isChordless.reverse⟩

@[simp]
theorem isInducedPath_reverse_iff {p : G.Walk u v} :
    p.reverse.IsInducedPath ↔ p.IsInducedPath :=
  ⟨fun h ↦ by simpa using h.reverse, IsInducedPath.reverse⟩

/-- A contiguous subwalk of an induced path is an induced path. -/
theorem IsInducedPath.of_isSubwalk {u' v' : V} {p : G.Walk u v} {q : G.Walk u' v'}
    (hq : q.IsInducedPath) (h : p.IsSubwalk q) : p.IsInducedPath :=
  ⟨isPath_of_isSubwalk h hq.isPath, hq.isChordless.of_isSubwalk hq.isPath h⟩

theorem IsInducedPath.takeUntil [DecidableEq V] {p : G.Walk u v} (hp : p.IsInducedPath)
    (h : w ∈ p.support) : (p.takeUntil w h).IsInducedPath :=
  hp.of_isSubwalk (p.isSubwalk_takeUntil h)

theorem IsInducedPath.dropUntil [DecidableEq V] {p : G.Walk u v} (hp : p.IsInducedPath)
    (h : w ∈ p.support) : (p.dropUntil w h).IsInducedPath :=
  hp.of_isSubwalk (p.isSubwalk_dropUntil h)

theorem IsInducedPath.take {p : G.Walk u v} (hp : p.IsInducedPath) (n : ℕ) :
    (p.take n).IsInducedPath :=
  hp.of_isSubwalk (p.isSubwalk_take n)

theorem IsInducedPath.drop {p : G.Walk u v} (hp : p.IsInducedPath) (n : ℕ) :
    (p.drop n).IsInducedPath :=
  hp.of_isSubwalk (p.isSubwalk_drop n)

/-- An embedding carries induced paths to induced paths. -/
theorem IsInducedPath.map (f : G ↪g H) {p : G.Walk u v} (hp : p.IsInducedPath) :
    (p.map f.toHom).IsInducedPath :=
  ⟨hp.isPath.map f.injective, hp.isChordless.map f⟩

@[simp]
theorem isInducedPath_map_iff (f : G ↪g H) {p : G.Walk u v} :
    (p.map f.toHom).IsInducedPath ↔ p.IsInducedPath :=
  ⟨fun h ↦ ⟨(isPath_map_iff_of_injective f.injective).1 h.isPath,
    isChordless_map_iff.1 h.isChordless⟩, IsInducedPath.map f⟩

/-- A walk with all its vertices in `s` is an induced path exactly when its lift to the induced
subgraph `G[s]` is one. -/
@[simp]
theorem isInducedPath_induce_iff {s : Set V} {p : G.Walk u v} (hs : ∀ y ∈ p.support, y ∈ s) :
    (p.induce s hs).IsInducedPath ↔ p.IsInducedPath := by
  simpa using (isInducedPath_map_iff (Embedding.induce s) (p := p.induce s hs)).symm

/-- The ends of an induced path are adjacent exactly when the path is a single edge. -/
theorem IsInducedPath.adj_iff_length_eq_one {p : G.Walk u v} (hp : p.IsInducedPath) :
    G.Adj u v ↔ p.length = 1 :=
  ⟨fun h ↦ hp.isPath.length_eq_one_of_mem_edges
    (hp.isChordless.mem_edges p.start_mem_support p.end_mem_support h), adj_of_length_eq_one⟩

/-- Two vertices of an induced path are adjacent exactly at consecutive positions. -/
theorem IsInducedPath.adj_getVert_iff_succ {p : G.Walk u v} (hp : p.IsInducedPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j ∨ j + 1 = i := by
  classical
  let e := hp.isPath.pathGraphIsoToSubgraph
  have h := e.map_rel_iff (a := ⟨i, Nat.lt_succ_of_le hi⟩) (b := ⟨j, Nat.lt_succ_of_le hj⟩)
  rw [Subgraph.coe_adj, (isInducedPath_iff_isInduced.mp hp).2.adj, pathGraph_adj] at h
  have image (k : Fin (p.length + 1)) : (e k).val = p.getVert k := by
    -- Mathlib defines the isomorphism by indexing the support list.
    exact p.support_getElem_eq_getVert (n := k.val) (by simp; omega)
  rw [image, image] at h
  exact h

/-- An induced path containing a common neighbour of its ends has length two. -/
theorem IsInducedPath.length_eq_two_of_mem_support {p : G.Walk u v} (hp : p.IsInducedPath)
    (hw : w ∈ p.support) (hu : G.Adj u w) (hv : G.Adj v w) : p.length = 2 := by
  obtain ⟨i, rfl, hi⟩ := mem_support_iff_exists_getVert.mp hw
  have := (hp.adj_getVert_iff_succ (Nat.zero_le _) hi).mp (by simpa using hu)
  have := (hp.adj_getVert_iff_succ le_rfl hi).mp (by simpa using hv)
  omega

/-- **Extension of induced paths.** Appending to an induced path from `u` to `v` an edge from `v`
to a new vertex `w` with no other neighbour on the path gives an induced path. -/
theorem IsInducedPath.concat {p : G.Walk u v} (hp : p.IsInducedPath) (h : G.Adj v w)
    (hw : w ∉ p.support) (hn : ∀ y ∈ p.support, y ≠ v → ¬G.Adj y w) :
    (p.concat h).IsInducedPath := by
  refine ⟨hp.isPath.concat hw h, ?_⟩
  rw [concat_eq_append]
  refine hp.isChordless.append_of_forall_mem_support (A := {y | y ∈ p.support ∧ y ≠ v})
    (B := {w}) h.isChordless_toWalk (fun y hy z hz ↦ hz ▸ hn y hy.1 hy.2) (fun y hy ↦ ?_)
    (fun y hy ↦ ?_)
  · exact (eq_or_ne y v).imp (fun hyv ↦ by simp [hyv]) fun hyv ↦ ⟨hy, hyv⟩
  · simp only [support_cons, support_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact .inl p.end_mem_support
    · exact .inr rfl

/-- Extend both ends of an induced path by distinct, nonadjacent outside vertices,
each having only the corresponding end as a neighbour on the path. -/
theorem IsInducedPath.cons_concat {p : G.Walk u v} (hp : p.IsInducedPath)
    (hwu : G.Adj w u) (hvx : G.Adj v x) (hwx : Gᶜ.Adj w x)
    (hw : w ∉ p.support) (hx : x ∉ p.support)
    (hl : ∀ y ∈ p.support, G.Adj y w → y = u)
    (hr : ∀ y ∈ p.support, G.Adj y x → y = v) :
    ((p.cons hwu).concat hvx).IsInducedPath := by
  have h := hp.reverse.concat hwu.symm (by simpa using hw) fun y hy hne ha ↦
    hne (hl y (by simpa using hy) ha)
  have h' : (p.cons hwu).IsInducedPath := by simpa using h.reverse
  refine h'.concat hvx (by simp [hx, hwx.ne.symm]) ?_
  intro y hy hne ha
  rw [support_cons, List.mem_cons] at hy
  exact hy.elim (fun he ↦ hwx.2 (he ▸ ha)) fun hm ↦ hne (hr y hm ha)

/-- A segment of an induced path avoiding both ends but containing a neighbour
of each is the whole interior. It runs from the second to the penultimate vertex
and is two edges shorter than the original path. -/
theorem IsInducedPath.interior_eq_of_isSubwalk {s t : V} {p : G.Walk u v} {q : G.Walk s t}
    (hp : p.IsInducedPath) (hsub : q.IsSubwalk p)
    (hu : u ∉ q.support) (hv : v ∉ q.support)
    (huq : ∃ w ∈ q.support, G.Adj w u) (hvq : ∃ w ∈ q.support, G.Adj w v) :
    p.length = q.length + 2 ∧ s = p.snd ∧ t = p.penultimate ∧
      p.interior = {w | w ∈ q.support} := by
  have first {x y z : V} {l : G.Walk x y} {m : G.Walk y z}
      (h : (l.append m).IsInducedPath) (hx : x ∉ m.support)
      (hadj : ∃ w ∈ m.support, G.Adj w x) : s(x, y) ∈ l.edges := by
    obtain ⟨w, hw, hwx⟩ := hadj
    have hmem := h.isChordless.mem_edges (l.append m).start_mem_support
      (support_subset_support_append_right _ _ hw) hwx.symm
    rw [edges_append, List.mem_append] at hmem
    have he := hmem.resolve_right fun he ↦ hx (m.fst_mem_support_of_mem_edges he)
    have hwy : w = y := by
      by_contra hn
      exact h.isPath.ne_of_mem_support_of_append hn (l.snd_mem_support_of_mem_edges he) hw rfl
    rwa [hwy] at he
  obtain ⟨l, r, rfl⟩ := hsub
  have hlq := hp.of_isSubwalk (isSubwalk_of_append_left rfl)
  have hqr := hp.of_isSubwalk (isSubwalk_of_append_right (append_assoc l q r).symm)
  have hl := first hlq hu huq
  have hr : s(v, t) ∈ r.edges := by
    have hrev := hqr.reverse
    rw [reverse_append] at hrev
    simpa using first hrev (by simpa using hv) (by simpa using hvq)
  have hlp := hlq.of_isSubwalk (isSubwalk_of_append_left rfl)
  have hrp := hqr.of_isSubwalk (isSubwalk_of_append_right rfl)
  have hr' : s(t, v) ∈ r.edges := Sym2.eq_swap ▸ hr
  refine ⟨?_, hp.isPath.eq_snd_of_mem_edges (by simp [hl]),
    hp.isPath.eq_penultimate_of_mem_edges (by simp [hr]), ?_⟩
  · simp only [length_append, hlp.isPath.length_eq_one_of_mem_edges hl,
      hrp.isPath.length_eq_one_of_mem_edges hr']
    omega
  · ext w
    rw [mem_interior, Set.mem_ofPred_eq, mem_support_append_iff, mem_support_append_iff,
      hlp.isPath.eq_adj_toWalk_of_mem_edges hl, hrp.isPath.eq_adj_toWalk_of_mem_edges hr']
    simp only [Adj.support_toWalk, List.mem_cons]
    grind [start_mem_support, end_mem_support]

/-! ### Holes -/

/-- A closed walk is a *hole* if it is a chordless cycle of length at least four. A hole of the
complement `Gᶜ` is an *antihole* of `G`. -/
structure IsHole (c : G.Walk u u) : Prop where
  /-- A hole is a cycle. -/
  isCycle : c.IsCycle
  /-- A hole is chordless. -/
  isChordless : c.IsChordless
  /-- A hole has length at least four. -/
  four_le_length : 4 ≤ c.length

theorem isHole_iff {c : G.Walk u u} :
    c.IsHole ↔ c.IsCycle ∧ c.IsChordless ∧ 4 ≤ c.length :=
  ⟨fun h ↦ ⟨h.isCycle, h.isChordless, h.four_le_length⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- A closed walk is a hole exactly when it is a cycle of length at least four whose subgraph is
induced. -/
theorem isHole_iff_isInduced {c : G.Walk u u} :
    c.IsHole ↔ c.IsCycle ∧ c.toSubgraph.IsInduced ∧ 4 ≤ c.length := by
  rw [isHole_iff, isInduced_toSubgraph]

theorem IsHole.reverse {c : G.Walk u u} (hc : c.IsHole) : c.reverse.IsHole :=
  ⟨hc.isCycle.reverse, hc.isChordless.reverse, by simpa using hc.four_le_length⟩

@[simp]
theorem isHole_reverse_iff {c : G.Walk u u} : c.reverse.IsHole ↔ c.IsHole :=
  ⟨fun h ↦ by simpa using h.reverse, IsHole.reverse⟩

/-- An embedding carries holes to holes. -/
theorem IsHole.map (f : G ↪g H) {c : G.Walk u u} (hc : c.IsHole) : (c.map f.toHom).IsHole :=
  ⟨hc.isCycle.map f.injective, hc.isChordless.map f, by simpa using hc.four_le_length⟩

@[simp]
theorem isHole_map_iff (f : G ↪g H) {c : G.Walk u u} : (c.map f.toHom).IsHole ↔ c.IsHole :=
  ⟨fun h ↦ ⟨(isCycle_map_iff_of_injective f.injective).1 h.isCycle,
    isChordless_map_iff.1 h.isChordless, by simpa using h.four_le_length⟩, IsHole.map f⟩

/-- A closed walk with all its vertices in `s` is a hole exactly when its lift to the induced
subgraph `G[s]` is one. -/
@[simp]
theorem isHole_induce_iff {s : Set V} {c : G.Walk u u} (hs : ∀ y ∈ c.support, y ∈ s) :
    (c.induce s hs).IsHole ↔ c.IsHole := by
  simpa using (isHole_map_iff (Embedding.induce s) (c := c.induce s hs)).symm

/-- A hole of length `n` spans an induced copy of `cycleGraph n`. -/
theorem IsHole.cycleGraph_isIndContained {c : G.Walk u u} (hc : c.IsHole) :
    cycleGraph c.length ⊴ G :=
  hc.isChordless.cycleGraph_isIndContained hc.isCycle

/-- **Closing up two induced paths.** Let `p` and `q` be internally disjoint induced paths between
two distinct nonadjacent vertices `u` and `v`, with no edge between the interior of `p` and the
interior of `q`. Then `p` followed by the reverse of `q` is a hole, of length
`p.length + q.length`. -/
theorem IsInducedPath.isHole_append_reverse {p q : G.Walk u v} (hp : p.IsInducedPath)
    (hq : q.IsInducedPath) (huv : u ≠ v) (hadj : ¬G.Adj u v)
    (hd : p.InternallyDisjoint q) (hpq : ∀ y ∈ p.interior, ∀ z ∈ q.interior, ¬G.Adj y z) :
    (p.append q.reverse).IsHole := by
  -- both paths have length at least two, since their ends are distinct and nonadjacent
  have two_le {r : G.Walk u v} (hr : r.IsInducedPath) : 2 ≤ r.length := by
    have h0 : r.length ≠ 0 := fun h ↦ huv (r.eq_of_length_eq_zero h)
    have h1 : r.length ≠ 1 := fun h ↦ hadj (hr.adj_iff_length_eq_one.2 h)
    lia
  have hp2 := two_le hp
  have hq2 := two_le hq
  -- `p ≠ q`, since `p` has an interior vertex, which `q` does not share
  have hne : p ≠ q := by
    rintro rfl
    obtain ⟨y, hy, hyu, hyv⟩ := p.exists_mem_support_ne_ne huv hadj
    exact (internallyDisjoint_def.1 hd y hy hy).elim hyu hyv
  refine ⟨hd.isCycle_append_reverse hp.isPath hq.isPath hne, ?_, by simp; lia⟩
  · refine hp.isChordless.append_of_forall_mem_support (A := p.interior) (B := q.interior)
      hq.isChordless.reverse hpq (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · obtain rfl | rfl | h := mem_support_iff_eq_or_mem_interior.1 hy
      exacts [.inl (by simp), .inl (by simp), .inr h]
    · obtain rfl | rfl | h := mem_support_iff_eq_or_mem_interior.1 hy
      exacts [.inl (by simp), .inl (by simp), .inr (by simpa using h)]

/-- **Closing up through a vertex.** A vertex `x` outside an induced path `p` of length at least
two, adjacent to both ends of `p` and to no interior vertex of `p`, closes `p` up into a hole of
length `p.length + 2`. -/
theorem IsInducedPath.isHole_concat_concat {p : G.Walk u v} (hp : p.IsInducedPath)
    (hl : 2 ≤ p.length) (hx : x ∉ p.support) (hux : G.Adj u x) (hvx : G.Adj v x)
    (hn : ∀ y ∈ p.interior, ¬G.Adj y x) : ((p.concat hvx).concat hux.symm).IsHole := by
  have huv : u ≠ v := by
    rintro rfl
    have := length_eq_zero_iff.2 (isPath_iff_nil.1 hp.isPath)
    lia
  have hadj : ¬G.Adj u v := fun h ↦ by have := hp.adj_iff_length_eq_one.1 h; lia
  -- the path `u x v` is induced, and its interior is `{x}`
  have hxu : x ≠ u := fun h ↦ hx (h ▸ p.start_mem_support)
  have hxv : x ≠ v := fun h ↦ hx (h ▸ p.end_mem_support)
  have hq : (hux.toWalk.concat hvx.symm).IsInducedPath := by
    refine hux.isInducedPath_toWalk.concat hvx.symm (by simp [huv.symm, hxv.symm]) ?_
    simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl) hy
    exacts [hadj, absurd rfl hy]
  have hqi (z : V) (hz : z ∈ (hux.toWalk.concat hvx.symm).interior) : z = x := by
    simp only [mem_interior, support_concat, Adj.support_toWalk, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    obtain ⟨rfl | rfl | rfl, hzu, hzv⟩ := hz
    exacts [absurd rfl hzu, rfl, absurd rfl hzv]
  convert hp.isHole_append_reverse hq huv hadj ?_ ?_ using 1
  · rw [concat_eq_append, concat_eq_append, ← append_assoc]
    simp
  · exact internallyDisjoint_iff_disjoint_interior.2 <|
      Set.disjoint_left.2 fun y hyp hyq ↦ hx (hqi y hyq ▸ (mem_interior.1 hyp).1)
  · intro y hy z hz
    exact hqi z hz ▸ hn y hy

/-- Close a nontrivial induced path through two adjacent outside vertices, each adjacent
on the path only to its corresponding end. The resulting hole has length `p.length + 3`. -/
theorem IsInducedPath.isHole_concat_concat_concat {p : G.Walk u v} (hp : p.IsInducedPath)
    (hl : 1 ≤ p.length) (hvw : G.Adj v w) (hwx : G.Adj w x) (hxu : G.Adj x u)
    (hw : w ∉ p.support) (hx : x ∉ p.support)
    (hnw : ∀ z ∈ p.support, G.Adj z w → z = v)
    (hnx : ∀ z ∈ p.support, G.Adj z x → z = u) :
    (((p.concat hvw).concat hwx).concat hxu).IsHole := by
  have h := hp.concat hvw hw fun z hz hne ha ↦ hne (hnw z hz ha)
  refine h.isHole_concat_concat (by simp; omega) (by simp [hx, hwx.ne.symm])
    hxu.symm hwx ?_
  intro z hz ha
  obtain ⟨hm, hzu, hzw⟩ := mem_interior.mp hz
  exact hzu (hnx z (by simpa [hzw] using hm) ha)

/-- For an induced three-edge path, an induced antipath between its internal vertices
closes through the two ends to form a hole of length `r.length + 3` in the complement,
provided both ends are adjacent to every interior vertex of the antipath. -/
theorem IsInducedPath.exists_isHole_compl_of_length_eq_three {p : G.Walk u v}
    (hp : p.IsInducedPath) (hl : p.length = 3)
    {r : Gᶜ.Walk p.snd p.penultimate} (hr : r.IsInducedPath)
    (hu : ∀ w ∈ r.interior, G.Adj u w) (hv : ∀ w ∈ r.interior, G.Adj v w) :
    ∃ (htu : Gᶜ.Adj p.penultimate u) (huv : Gᶜ.Adj u v) (hvs : Gᶜ.Adj v p.snd),
      (((r.concat htu).concat huv).concat hvs).IsHole := by
  have hnil : ¬p.Nil := not_nil_iff_lt_length.mpr (by omega)
  have hus := p.adj_snd hnil
  have htv := p.adj_penultimate hnil
  have huv : Gᶜ.Adj v u := Adj.symm ((G.compl_adj _ _).mpr ⟨hp.isPath.nil_iff_eq.not.mp hnil,
    fun h ↦ by have := hp.adj_iff_length_eq_one.mp h; omega⟩)
  have hst : G.Adj p.snd p.penultimate := by
    simpa only [snd, penultimate, hl] using p.adj_getVert_succ (i := 1) (by omega)
  have hsv : Gᶜ.Adj p.snd v := by
    have hn := (hp.adj_getVert_iff_succ (i := 1) (by omega) le_rfl).not.mpr (by omega)
    exact (G.compl_adj _ _).mpr
      ⟨G.ne_of_adj_of_not_adj hus.symm ((G.compl_adj _ _).mp huv).2, by simpa [snd] using hn⟩
  have hut : Gᶜ.Adj u p.penultimate := by
    have hn := (hp.adj_getVert_iff_succ (i := 0) (j := p.length - 1)
      (by omega) (by omega)).not.mpr (by omega)
    exact (G.compl_adj _ _).mpr
      ⟨(G.ne_of_adj_of_not_adj htv ((G.compl_adj _ _).mp huv.symm).2).symm,
        by simpa [penultimate] using hn⟩
  have hrpos := not_nil_iff_lt_length.mp (hr.isPath.nil_iff_eq.not.mpr hst.ne)
  have outside {a b z : V} {q : Gᶜ.Walk a b}
      (hz : ∀ w ∈ q.interior, G.Adj z w) (ha : Gᶜ.Adj z a) (hb : G.Adj z b) :
      z ∉ q.support ∧ ∀ w ∈ q.support, Gᶜ.Adj w z → w = a := by
    refine ⟨fun h ↦ ?_, fun w hw hadj ↦ ?_⟩
    · rcases mem_support_iff_eq_or_mem_interior.mp h with h | h | h
      · exact ha.ne h
      · exact hb.ne h
      · exact (hz z h).ne rfl
    · rcases mem_support_iff_eq_or_mem_interior.mp hw with h | rfl | h
      · exact h
      · exact (((G.compl_adj _ _).mp hadj.symm).2 hb).elim
      · exact (((G.compl_adj _ _).mp hadj.symm).2 (hz w h)).elim
  obtain ⟨hnv, hsv'⟩ := outside (q := r) hv hsv.symm htv.symm
  obtain ⟨hnu, hut'⟩ := outside (q := r.reverse) (by simpa using hu) hut hus
  exact ⟨hut.symm, huv.symm, hsv.symm, hr.isHole_concat_concat_concat hrpos
    hut.symm huv.symm hsv.symm (by simpa using hnu) hnv (by simpa using hut') hsv'⟩

end Walk

/-- Every nonempty finite vertex set contains a longest induced path. -/
theorem exists_longest_isInducedPath (G : SimpleGraph V) {X : Set V}
    (hf : X.Finite) (hne : X.Nonempty) :
    ∃ (a b : V) (q : G.Walk a b), q.IsInducedPath ∧
      (∀ w ∈ q.support, w ∈ X) ∧
      ∀ {s t : V} (r : G.Walk s t), r.IsInducedPath → (∀ w ∈ r.support, w ∈ X) →
        r.length ≤ q.length := by
  let L := {n | ∃ (a b : V) (q : G.Walk a b), q.IsInducedPath ∧
    (∀ w ∈ q.support, w ∈ X) ∧ q.length = n}
  have hb : L ⊆ Set.Iic X.ncard := by
    rintro _ ⟨a, b, q, hq, hs, rfl⟩
    have h := List.Nodup.length_le_ncard hq.isPath.support_nodup hf hs
    rw [Walk.length_support] at h
    exact (Nat.le_succ _).trans h
  obtain ⟨u, hu⟩ := hne
  have hm : 0 ∈ L := ⟨u, u, .nil, .nil, by simpa, rfl⟩
  have hbd : BddAbove L := ⟨_, hb⟩
  obtain ⟨a, b, q, hq, hsub, he⟩ := Nat.sSup_mem (s := L) ⟨_, hm⟩ hbd
  have hmax : ∀ {n}, n ∈ L → n ≤ q.length := fun h ↦ (le_csSup hbd h).trans_eq he.symm
  exact ⟨a, b, q, hq, hsub, fun r hr hs ↦ hmax ⟨_, _, r, hr, hs, rfl⟩⟩

end SimpleGraph
