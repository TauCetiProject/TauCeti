/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.DepthFirstForest.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

/-!
# Depth-first forests of simple graphs: normality, spanning trees, low points, and root cut vertices

This file applies depth-first forests (`TauCeti.IsDFSForest`) to a simple graph `G` through its
symmetric irreflexive adjacency relation `G.Adj`.

Every edge of `G` joins an ancestor and a descendant (normality), so the descendants of each root
form a connected component of `G` and the parent edges form an acyclic spanning subgraph with the
same reachability relation as `G` — in particular, a normal spanning tree whenever `G` is
connected. For any vertex `v`, `TauCeti.lowPoint G pre parent v` is the smallest discovery time
reachable from `v` by following tree edges down to a descendant `w` and then at most one further
edge `w – x` that is not the parent edge of `w`. The subtree-boundary characterizations relate
`lowPoint` to edges escaping the subtree of a child `v` of `u`, and show that a root is a cut
vertex of `G` exactly when it has at least two distinct children.

## Main definitions

* `TauCeti.lowPoint G pre parent v`: the least of `pre v` and the discovery times `pre x` over
  edges `G.Adj w x` with `IsAncestor parent v w` and `parent w ≠ some x`.

## Main results

* `TauCeti.IsDFSForest.isAncestor_or_isAncestor_of_adj`: in a depth-first forest of a simple
  graph, every edge joins an ancestor and a descendant (normality).
* `TauCeti.IsDFSForest.isAcyclic_fromRel`: the undirected tree-edge graph
  `SimpleGraph.fromRel fun a b ↦ parent b = some a` of any depth-first forest is acyclic.
* `TauCeti.IsDFSForest.reachable_fromRel_iff`: for a simple graph, reachability in the tree-edge
  graph agrees with reachability in `G`.
* `TauCeti.IsDFSForest.isTree_fromRel` and `TauCeti.IsDFSForest.isTree_fromRel_iff`: the
  tree-edge graph of a depth-first forest of `G` is a spanning tree if and only if `G` is
  connected.
* `TauCeti.IsDFSForest.not_adj_of_parent_eq_some_of_ne`: subtrees of distinct children of a vertex
  have no edge between them.
* `TauCeti.IsDFSForest.isAncestor_and_ne_of_adj`: every edge leaving the subtree of `v` ends at a
  proper ancestor of `v`.
* `TauCeti.IsDFSForest.pre_le_lowPoint_iff`: for a child `v` of `u`, `pre u ≤ lowPoint v` holds
  exactly when no edge joins the subtree of `v` to a proper ancestor of `u`.
* `TauCeti.IsDFSForest.lowPoint_eq_pre_iff_of_parent_eq_some` and
  `TauCeti.IsDFSForest.pre_lt_lowPoint_iff`: for a child `v` of `u`, `lowPoint v = pre v` (and
  equivalently `pre u < lowPoint v`) holds exactly when `u – v` is the only edge leaving the
  subtree of `v`.
* `TauCeti.IsDFSForest.isCutVertex_iff_of_parent_eq_none`: a root is a cut vertex of `G` if and
  only if it has at least two distinct children.

## References

* Reinhard Diestel, *Graph Theory*, sixth edition (2025), Chapter 1, Section 1.5 (normal trees,
  Lemma 1.5.4, Proposition 1.5.5, Exercises 27 and 29).
* Jeff Erickson, *Algorithms*, first edition (2019), Chapter 6, "Depth-First Search", Section 6.1.
-/

public section

namespace TauCeti

variable {V : Type*}

/-! ### Ancestors, tree-edge graphs, and general forest structure -/

section GeneralForest

variable {r : V → V → Prop} {pre post : V → ℕ} {parent : V → Option V} {u v w : V}

/-- `u` is an ancestor of `v` exactly when `u = v` or some child of `u` is an ancestor of `v`. -/
theorem isAncestor_iff_eq_or_exists_child :
    IsAncestor parent u v ↔ u = v ∨ ∃ c, parent c = some u ∧ IsAncestor parent c v := by
  rw [isAncestor_def, Relation.ReflTransGen.cases_head_iff]
  simp only [isAncestor_def]

/-- Every proper ancestor of a vertex is an ancestor of its parent. -/
theorem IsAncestor.of_ne_of_parent_eq_some (huv : IsAncestor parent u v) (hne : u ≠ v)
    (hp : parent v = some w) : IsAncestor parent u w := by
  obtain rfl | ⟨p, hvp, hup⟩ := isAncestor_iff_eq_or_exists.mp huv
  · exact absurd rfl hne
  · obtain rfl : p = w := Option.some.inj (hvp.symm.trans hp)
    exact hup

/-- The only ancestor of a root is itself. -/
theorem eq_of_isAncestor_of_parent_eq_none (huv : IsAncestor parent u v)
    (hv : parent v = none) : u = v := by
  obtain rfl | ⟨p, hvp, -⟩ := isAncestor_iff_eq_or_exists.mp huv
  · rfl
  · exact absurd (hvp.symm.trans hv) (Option.some_ne_none p)

/-- Every ancestor-descendant pair is joined in the tree-edge graph by a walk staying between them
in the ancestor order. -/
theorem IsAncestor.exists_walk_fromRel (huv : IsAncestor parent u v) :
    ∃ p : (SimpleGraph.fromRel fun a b ↦ parent b = some a).Walk u v,
      ∀ z ∈ p.support, IsAncestor parent u z ∧ IsAncestor parent z v := by
  induction huv using IsAncestor.tail_induction_on with
  | refl =>
    exact ⟨.nil, fun z hz ↦ by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact ⟨.rfl, .rfl⟩⟩
  | @tail b c hub hbc ih =>
    obtain ⟨p, hp⟩ := ih
    rcases eq_or_ne b c with rfl | hne
    · exact ⟨p, hp⟩
    have hadj : (SimpleGraph.fromRel fun a b ↦ parent b = some a).Adj b c :=
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, .inl hbc⟩
    refine ⟨p.concat hadj, fun z hz ↦ ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · obtain ⟨huz, hzb⟩ := hp z hz
      exact ⟨huz, hzb.tail hbc⟩
    · exact ⟨hub.tail hbc, .rfl⟩

/-- Every ancestor reaches every descendant in the tree-edge graph. -/
theorem IsAncestor.reachable_fromRel (huv : IsAncestor parent u v) :
    (SimpleGraph.fromRel fun a b ↦ parent b = some a).Reachable u v :=
  let ⟨p, _⟩ := huv.exists_walk_fromRel
  ⟨p⟩

/-- A nonempty list has an element whose image under `f` is not strictly exceeded by any other
element of the list. -/
private theorem exists_mem_not_lt_of_ne_nil {α : Type*} [Preorder α] (f : V → α) :
    ∀ {l : List V}, l ≠ [] → ∃ z ∈ l, ∀ w ∈ l, ¬f z < f w
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_singleton_self x, fun _ hw ↦ by
      rw [List.mem_singleton.mp hw]
      exact lt_irrefl _⟩
  | x :: y :: t, _ => by
    obtain ⟨z, hz, hmax⟩ := exists_mem_not_lt_of_ne_nil f (List.cons_ne_nil y t)
    by_cases hxz : f z < f x
    · refine ⟨x, List.mem_cons_self, fun w hw hxw ↦ ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact lt_irrefl _ hxw
      · exact hmax w hw' (hxz.trans hxw)
    · refine ⟨z, List.mem_cons_of_mem x hz, fun w hw hzw ↦ ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hxz hzw
      · exact hmax w hw' hzw

/-- If `f` increases strictly from every parent to its child, then the undirected graph of parent
edges is acyclic. -/
theorem isAcyclic_fromRel_of_lt {α : Type*} [Preorder α] {parent : V → Option V} {f : V → α}
    (hf : ∀ a b, parent b = some a → f a < f b) :
    (SimpleGraph.fromRel fun a b ↦ parent b = some a).IsAcyclic := by
  classical
  intro v c hc
  -- Rotate the cycle to a vertex `z` of maximal `f`-value; both its neighbours must be `parent z`.
  obtain ⟨z, hz, hmax⟩ := exists_mem_not_lt_of_ne_nil f c.support_ne_nil
  let d := c.rotate z hz
  have hd : d.IsCycle := hc.rotate hz
  have hpar : ∀ {w}, (SimpleGraph.fromRel fun a b ↦ parent b = some a).Adj z w →
      w ∈ d.support → parent z = some w := by
    intro w hadj hwd
    have hwc : w ∈ c.support := (SimpleGraph.Walk.mem_support_rotate_iff c z hz).mp hwd
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp hadj).right with hzw | hwz
    · exact absurd (hf z w hzw) (hmax w hwc)
    · exact hwz
  have hsnd : parent z = some d.snd := hpar (d.adj_snd hd.not_nil) (d.getVert_mem_support 1)
  have hpen : parent z = some d.penultimate :=
    hpar (d.adj_penultimate hd.not_nil).symm (d.getVert_mem_support (d.length - 1))
  exact hd.snd_ne_penultimate (Option.some.inj (hsnd.symm.trans hpen))

namespace IsDFSForest

/-- Two ancestors of the same vertex are comparable in the ancestor order. -/
theorem isAncestor_or_isAncestor_of_isAncestor (h : IsDFSForest r pre post parent) {a b : V}
    (ha : IsAncestor parent a v) (hb : IsAncestor parent b v) :
    IsAncestor parent a b ∨ IsAncestor parent b a := by
  obtain ⟨hapre, hapost⟩ := (h.isAncestor_iff a v).mp ha
  obtain ⟨hbpre, hbpost⟩ := (h.isAncestor_iff b v).mp hb
  rcases le_total (pre a) (pre b) with hab | hba
  · exact .inl ((h.isAncestor_iff_pre_mem_Ico a b).mpr
      ⟨hab, hbpre.trans_lt ((h.pre_lt_post v).trans_le hapost)⟩)
  · exact .inr ((h.isAncestor_iff_pre_mem_Ico b a).mpr
      ⟨hba, hapre.trans_lt ((h.pre_lt_post v).trans_le hbpost)⟩)

/-- Every vertex in a depth-first forest has a root ancestor. -/
theorem exists_parent_eq_none_and_isAncestor (h : IsDFSForest r pre post parent) (v : V) :
    ∃ x, parent x = none ∧ IsAncestor parent x v := by
  obtain ⟨n, hn⟩ : ∃ n, pre v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    cases hp : parent v with
    | none => exact ⟨v, hp, .rfl⟩
    | some p =>
      obtain ⟨x, hx, hxp⟩ := ih _ (hn ▸ h.pre_lt_pre_of_parent_eq_some hp) p rfl
      exact ⟨x, hx, hxp.tail hp⟩

/-- Every vertex in a depth-first forest has a unique root ancestor. -/
theorem existsUnique_parent_eq_none_and_isAncestor (h : IsDFSForest r pre post parent) (v : V) :
    ∃! x, parent x = none ∧ IsAncestor parent x v := by
  obtain ⟨x, hx, hxv⟩ := h.exists_parent_eq_none_and_isAncestor v
  refine ⟨x, ⟨hx, hxv⟩, fun y ⟨hy, hyv⟩ ↦ ?_⟩
  rcases h.isAncestor_or_isAncestor_of_isAncestor hyv hxv with hyx | hxy
  · exact eq_of_isAncestor_of_parent_eq_none hyx hx
  · exact (eq_of_isAncestor_of_parent_eq_none hxy hy).symm

/-- Distinct children of the same vertex are incomparable in the ancestor order. -/
theorem not_isAncestor_of_parent_eq_some_of_ne (h : IsDFSForest r pre post parent) {v' : V}
    (hv : parent v = some u) (hv' : parent v' = some u) (hne : v ≠ v') :
    ¬IsAncestor parent v v' := by
  intro hvv'
  have hvu : IsAncestor parent v u := hvv'.of_ne_of_parent_eq_some hne hv'
  have huv : IsAncestor parent u v := isAncestor_of_parent_eq_some hv
  have heq : u = v := h.isAncestor_antisymm huv hvu
  exact (h.pre_lt_pre_of_parent_eq_some hv).ne (congrArg pre heq)

/-- Descendants of incomparable vertices are incomparable. -/
theorem not_isAncestor_of_not_isAncestor (h : IsDFSForest r pre post parent) {v' w' : V}
    (hvv' : ¬IsAncestor parent v v') (hv'v : ¬IsAncestor parent v' v)
    (hvw : IsAncestor parent v w) (hv'w' : IsAncestor parent v' w') :
    ¬IsAncestor parent w w' :=
  fun hww' ↦ (h.isAncestor_or_isAncestor_of_isAncestor (hvw.trans hww') hv'w').elim hvv' hv'v

/-- The undirected graph of parent edges of any depth-first forest is acyclic. -/
theorem isAcyclic_fromRel (h : IsDFSForest r pre post parent) :
    (SimpleGraph.fromRel fun a b ↦ parent b = some a).IsAcyclic :=
  isAcyclic_fromRel_of_lt fun _ _ ↦ h.pre_lt_pre_of_parent_eq_some

/-- A bidirectional arc in a depth-first forest joins an ancestor and a descendant. -/
theorem isAncestor_or_isAncestor_of_rel (h : IsDFSForest r pre post parent)
    (huv : r u v) (hvu : r v u) : IsAncestor parent u v ∨ IsAncestor parent v u := by
  rcases h.isAncestor_or_isAncestor_or_post_lt huv with h₁ | h₂ | h₃
  · exact .inl h₁
  · exact .inr h₂
  · exact absurd (h.pre_lt_post_of_rel v u hvu) h₃.not_gt

end IsDFSForest

end GeneralForest

/-! ### Undirected depth-first forests and spanning trees -/

section Undirected

variable {G : SimpleGraph V} {pre post : V → ℕ} {parent : V → Option V} {u v w x : V}

namespace IsDFSForest

/-- **Normality of undirected depth-first forests.** In a depth-first forest of a simple graph,
every edge joins an ancestor and a descendant. -/
theorem isAncestor_or_isAncestor_of_adj (h : IsDFSForest G.Adj pre post parent)
    {u v : V} (huv : G.Adj u v) : IsAncestor parent u v ∨ IsAncestor parent v u :=
  h.isAncestor_or_isAncestor_of_rel huv huv.symm

/-- The tree-edge graph of a depth-first forest of `G` is a spanning subgraph of `G`. -/
theorem fromRel_le (h : IsDFSForest G.Adj pre post parent) :
    (SimpleGraph.fromRel fun a b ↦ parent b = some a) ≤ G := by
  intro a b hab
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp hab).right with hba | hab'
  · exact h.rel_of_parent_eq_some a b hba
  · exact (h.rel_of_parent_eq_some b a hab').symm

/-- Every ancestor-descendant pair in a depth-first forest of `G` is joined by a walk in `G`
staying between them in the ancestor order. -/
theorem exists_walk_of_isAncestor (h : IsDFSForest G.Adj pre post parent)
    (huv : IsAncestor parent u v) :
    ∃ p : G.Walk u v, ∀ z ∈ p.support, IsAncestor parent u z ∧ IsAncestor parent z v := by
  obtain ⟨p, hp⟩ := huv.exists_walk_fromRel
  refine ⟨p.mapLe h.fromRel_le, fun z hz ↦ ?_⟩
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at hz
  exact hp z hz

/-- Every ancestor reaches every descendant in `G`. -/
theorem reachable_of_isAncestor (h : IsDFSForest G.Adj pre post parent)
    (huv : IsAncestor parent u v) : G.Reachable u v :=
  let ⟨p, _⟩ := h.exists_walk_of_isAncestor huv
  ⟨p⟩

/-- The subtree of a root is closed under edges of `G`. -/
theorem isAncestor_of_adj_of_parent_eq_none (h : IsDFSForest G.Adj pre post parent) {r : V}
    (hr : parent r = none) (hrw : IsAncestor parent r w) (hwx : G.Adj w x) :
    IsAncestor parent r x := by
  rcases h.isAncestor_or_isAncestor_of_adj hwx with hwx' | hxw'
  · exact hrw.trans hwx'
  · rcases h.isAncestor_or_isAncestor_of_isAncestor hrw hxw' with hrx | hxr
    · exact hrx
    · rw [eq_of_isAncestor_of_parent_eq_none hxr hr]

/-- Every vertex along a walk of `G` lies in the subtree of a root `r` if and only if the start of
the walk does. -/
theorem isAncestor_iff_of_mem_support_of_parent_eq_none (h : IsDFSForest G.Adj pre post parent)
    {r a b z : V} (hr : parent r = none) (p : G.Walk a b) (hz : z ∈ p.support) :
    IsAncestor parent r z ↔ IsAncestor parent r a := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    rfl
  | @cons a b' _ hadj p' ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · rfl
    · exact (ih hz').trans ⟨fun hrb ↦ h.isAncestor_of_adj_of_parent_eq_none hr hrb hadj.symm,
        fun hra ↦ h.isAncestor_of_adj_of_parent_eq_none hr hra hadj⟩

/-- The descendants of a root are exactly the vertices reachable from it in `G`. -/
theorem isAncestor_iff_reachable_of_parent_eq_none (h : IsDFSForest G.Adj pre post parent) {r : V}
    (hr : parent r = none) : IsAncestor parent r v ↔ G.Reachable r v := by
  refine ⟨h.reachable_of_isAncestor, fun ⟨p⟩ ↦ ?_⟩
  exact (h.isAncestor_iff_of_mem_support_of_parent_eq_none hr p p.end_mem_support).mpr .rfl

/-- Reachability in the tree-edge graph of a depth-first forest of `G` coincides with reachability
in `G`. -/
theorem reachable_fromRel_iff (h : IsDFSForest G.Adj pre post parent) :
    (SimpleGraph.fromRel fun a b ↦ parent b = some a).Reachable u v ↔ G.Reachable u v := by
  refine ⟨fun ⟨p⟩ ↦ ⟨p.mapLe h.fromRel_le⟩, fun huv ↦ ?_⟩
  obtain ⟨r, hr, hru⟩ := h.exists_parent_eq_none_and_isAncestor u
  have hrv : IsAncestor parent r v :=
    (h.isAncestor_iff_reachable_of_parent_eq_none hr).mpr
      ((h.reachable_of_isAncestor hru).trans huv)
  exact hru.reachable_fromRel.symm.trans hrv.reachable_fromRel

/-- The tree-edge graph is preconnected if and only if `G` is preconnected. -/
theorem preconnected_fromRel_iff (h : IsDFSForest G.Adj pre post parent) :
    (SimpleGraph.fromRel fun a b ↦ parent b = some a).Preconnected ↔ G.Preconnected :=
  forall₂_congr fun _ _ ↦ h.reachable_fromRel_iff

/-- The tree-edge graph is connected if and only if `G` is connected. -/
theorem connected_fromRel_iff (h : IsDFSForest G.Adj pre post parent) :
    (SimpleGraph.fromRel fun a b ↦ parent b = some a).Connected ↔ G.Connected :=
  ⟨fun hc ↦ @SimpleGraph.Connected.mk _ _
      (h.preconnected_fromRel_iff.mp hc.preconnected) hc.nonempty,
    fun hc ↦ @SimpleGraph.Connected.mk _ _
      (h.preconnected_fromRel_iff.mpr hc.preconnected) hc.nonempty⟩

/-- The tree-edge graph of a depth-first forest of `G` is a tree if and only if `G` is
connected. -/
theorem isTree_fromRel_iff (h : IsDFSForest G.Adj pre post parent) :
    (SimpleGraph.fromRel fun a b ↦ parent b = some a).IsTree ↔ G.Connected :=
  ⟨fun ht ↦ h.connected_fromRel_iff.mp ht.connected,
    fun hc ↦ ⟨h.connected_fromRel_iff.mpr hc, h.isAcyclic_fromRel⟩⟩

/-- For a connected simple graph, the tree edges of a depth-first forest form a spanning tree. -/
theorem isTree_fromRel (h : IsDFSForest G.Adj pre post parent) (hG : G.Connected) :
    (SimpleGraph.fromRel fun a b ↦ parent b = some a).IsTree :=
  h.isTree_fromRel_iff.mpr hG

/-- A depth-first forest of a connected simple graph has a unique root. -/
theorem existsUnique_parent_eq_none (h : IsDFSForest G.Adj pre post parent) (hG : G.Connected) :
    ∃! r, parent r = none := by
  obtain ⟨v⟩ := hG.nonempty
  obtain ⟨r, hr, -⟩ := h.exists_parent_eq_none_and_isAncestor v
  refine ⟨r, hr, fun r' hr' ↦ ?_⟩
  have hrr' : IsAncestor parent r r' :=
    (h.isAncestor_iff_reachable_of_parent_eq_none hr).mpr (hG.preconnected r r')
  exact (eq_of_isAncestor_of_parent_eq_none hrr' hr').symm

end IsDFSForest

end Undirected

/-! ### Low points and subtree boundaries -/

/-- The low point of `v` in a simple graph: the smallest discovery time among `pre v` and the
discovery times `pre x` of neighbours `x` of descendants `w` of `v`, excluding the edge from `w` to
its own parent. -/
noncomputable def lowPoint (G : SimpleGraph V) (pre : V → ℕ) (parent : V → Option V) (v : V) :
    ℕ :=
  sInf (insert (pre v)
    {n | ∃ w x, IsAncestor parent v w ∧ G.Adj w x ∧ parent w ≠ some x ∧ n = pre x})

section LowPoint

variable {G : SimpleGraph V} {pre post : V → ℕ} {parent : V → Option V} {u v w x : V}

/-- The low point of `v` never exceeds `pre v`. -/
theorem lowPoint_le_pre (G : SimpleGraph V) (pre : V → ℕ) (parent : V → Option V) (v : V) :
    lowPoint G pre parent v ≤ pre v :=
  Nat.sInf_le (Set.mem_insert _ _)

/-- Any non-parent edge out of a descendant of `v` bounds `lowPoint v` from above. -/
theorem lowPoint_le_pre_of_adj (hvw : IsAncestor parent v w) (hwx : G.Adj w x)
    (hp : parent w ≠ some x) : lowPoint G pre parent v ≤ pre x :=
  Nat.sInf_le (Set.mem_insert_of_mem _ ⟨w, x, hvw, hwx, hp, rfl⟩)

/-- `lowPoint v` is attained either by `pre v` itself or by `pre x` along a non-parent edge out of a
descendant of `v`. -/
theorem lowPoint_eq_pre_or_exists_adj (G : SimpleGraph V) (pre : V → ℕ)
    (parent : V → Option V) (v : V) :
    lowPoint G pre parent v = pre v ∨
      ∃ w x, IsAncestor parent v w ∧ G.Adj w x ∧ parent w ≠ some x ∧
        lowPoint G pre parent v = pre x :=
  Nat.sInf_mem (Set.insert_nonempty _ _)

/-- A lower bound on `lowPoint v` is equivalent to bounding `pre v` and every non-parent edge out
of the subtree of `v`. -/
theorem le_lowPoint_iff {m : ℕ} :
    m ≤ lowPoint G pre parent v ↔
      m ≤ pre v ∧ ∀ w x, IsAncestor parent v w → G.Adj w x → parent w ≠ some x → m ≤ pre x := by
  refine ⟨fun hm ↦ ⟨hm.trans (lowPoint_le_pre G pre parent v), fun w x hvw hwx hp ↦
      hm.trans (lowPoint_le_pre_of_adj hvw hwx hp)⟩, fun ⟨hmv, hall⟩ ↦ ?_⟩
  refine le_csInf (Set.insert_nonempty _ _) ?_
  rintro n (rfl | ⟨w, x, hvw, hwx, hp, rfl⟩)
  · exact hmv
  · exact hall w x hvw hwx hp

/-- `lowPoint v < m` holds when either `pre v < m` or some non-parent edge out of the subtree of
`v` reaches a vertex discovered before `m`. -/
theorem lowPoint_lt_iff {m : ℕ} :
    lowPoint G pre parent v < m ↔
      pre v < m ∨ ∃ w x, IsAncestor parent v w ∧ G.Adj w x ∧ parent w ≠ some x ∧ pre x < m := by
  rw [← not_le, le_lowPoint_iff, not_and_or, not_le]
  push Not
  rfl

/-- `lowPoint v = pre v` holds exactly when no non-parent edge out of the subtree of `v` reaches a
vertex discovered earlier than `v`. -/
theorem lowPoint_eq_pre_iff :
    lowPoint G pre parent v = pre v ↔
      ∀ w x, IsAncestor parent v w → G.Adj w x → parent w ≠ some x → pre v ≤ pre x := by
  rw [le_antisymm_iff]
  simp only [lowPoint_le_pre, true_and, le_lowPoint_iff, le_rfl]

/-- `lowPoint v < pre v` holds exactly when some non-parent edge out of the subtree of `v` reaches
a vertex discovered earlier than `v`. -/
theorem lowPoint_lt_pre_iff :
    lowPoint G pre parent v < pre v ↔
      ∃ w x, IsAncestor parent v w ∧ G.Adj w x ∧ parent w ≠ some x ∧ pre x < pre v := by
  rw [lowPoint_lt_iff]
  simp only [lt_irrefl, false_or]

namespace IsDFSForest

/-- Low points are monotone along the ancestor order: `lowPoint u ≤ lowPoint v` whenever `u` is an
ancestor of `v`. -/
theorem lowPoint_le_of_isAncestor (h : IsDFSForest G.Adj pre post parent)
    (huv : IsAncestor parent u v) : lowPoint G pre parent u ≤ lowPoint G pre parent v := by
  rcases lowPoint_eq_pre_or_exists_adj G pre parent v with hv | ⟨w, x, hvw, hwx, hp, hx⟩
  · exact hv ▸ (lowPoint_le_pre G pre parent u).trans ((h.isAncestor_iff u v).mp huv).left
  · exact hx ▸ lowPoint_le_pre_of_adj (huv.trans hvw) hwx hp

/-- No edge of `G` joins the subtrees of two incomparable vertices. -/
theorem not_adj_of_not_isAncestor (h : IsDFSForest G.Adj pre post parent) {v' w' : V}
    (hvv' : ¬IsAncestor parent v v') (hv'v : ¬IsAncestor parent v' v)
    (hvw : IsAncestor parent v w) (hv'w' : IsAncestor parent v' w') : ¬G.Adj w w' :=
  fun hadj ↦ (h.isAncestor_or_isAncestor_of_adj hadj).elim
    (h.not_isAncestor_of_not_isAncestor hvv' hv'v hvw hv'w')
    (h.not_isAncestor_of_not_isAncestor hv'v hvv' hv'w' hvw)

/-- No edge of `G` joins the subtrees of two distinct children of the same vertex. -/
theorem not_adj_of_parent_eq_some_of_ne (h : IsDFSForest G.Adj pre post parent) {v' w' : V}
    (hv : parent v = some u) (hv' : parent v' = some u) (hne : v ≠ v')
    (hvw : IsAncestor parent v w) (hv'w' : IsAncestor parent v' w') : ¬G.Adj w w' :=
  h.not_adj_of_not_isAncestor (h.not_isAncestor_of_parent_eq_some_of_ne hv hv' hne)
    (h.not_isAncestor_of_parent_eq_some_of_ne hv' hv hne.symm) hvw hv'w'

/-- Every edge leaving the subtree of `v` ends at a proper ancestor of `v`. -/
theorem isAncestor_and_ne_of_adj (h : IsDFSForest G.Adj pre post parent)
    (hvw : IsAncestor parent v w) (hvx : ¬IsAncestor parent v x) (hwx : G.Adj w x) :
    IsAncestor parent x v ∧ x ≠ v := by
  rcases h.isAncestor_or_isAncestor_of_adj hwx with hwx' | hxw'
  · exact absurd (hvw.trans hwx') hvx
  · rcases h.isAncestor_or_isAncestor_of_isAncestor hvw hxw' with hvx' | hxv'
    · exact absurd hvx' hvx
    · exact ⟨hxv', fun hxv ↦ hvx (hxv ▸ .rfl)⟩

/-- A walk starting in the subtree of `v` and ending outside it crosses a boundary edge to a proper
ancestor of `v` that lies on the walk. -/
theorem exists_adj_mem_support_of_isAncestor_of_not_isAncestor
    (h : IsDFSForest G.Adj pre post parent) {a b : V} (p : G.Walk a b)
    (ha : IsAncestor parent v a) (hb : ¬IsAncestor parent v b) :
    ∃ w x, IsAncestor parent v w ∧ ¬IsAncestor parent v x ∧ G.Adj w x ∧
      IsAncestor parent x v ∧ x ≠ v ∧ x ∈ p.support := by
  obtain ⟨d, hd, hfst, hsnd⟩ := p.exists_boundary_dart {z | IsAncestor parent v z} ha hb
  obtain ⟨hxv, hne⟩ := h.isAncestor_and_ne_of_adj hfst hsnd d.adj
  exact ⟨d.fst, d.snd, hfst, hsnd, d.adj, hxv, hne, p.dart_snd_mem_support_of_mem_darts hd⟩

/-- Every root has low point equal to its own discovery time. -/
theorem lowPoint_eq_pre_of_parent_eq_none (h : IsDFSForest G.Adj pre post parent)
    (hv : parent v = none) : lowPoint G pre parent v = pre v := by
  refine lowPoint_eq_pre_iff.mpr fun w x hvw hwx _ ↦ ?_
  have hvx : IsAncestor parent v x := h.isAncestor_of_adj_of_parent_eq_none hv hvw hwx
  exact ((h.isAncestor_iff v x).mp hvx).left

/-- For a child `v` of `u`, `pre u ≤ lowPoint v` holds if and only if no edge joins the subtree of
`v` to a proper ancestor of `u`. -/
theorem pre_le_lowPoint_iff (h : IsDFSForest G.Adj pre post parent) (hv : parent v = some u) :
    pre u ≤ lowPoint G pre parent v ↔
      ∀ w x, IsAncestor parent v w → G.Adj w x → IsAncestor parent x u → x = u := by
  refine ⟨fun hle w x hvw hwx hxu ↦ ?_, fun hno ↦ le_lowPoint_iff.mpr
      ⟨(h.pre_lt_pre_of_parent_eq_some hv).le, fun w x hvw hwx _ ↦ ?_⟩⟩
  · by_contra hne
    have hpar : parent w ≠ some x := by
      intro hwx'
      have hux : IsAncestor parent u x := by
        rcases eq_or_ne w v with rfl | hwv
        · exact (Option.some.inj (hv.symm.trans hwx')) ▸ .rfl
        · exact (hvw.of_ne_of_parent_eq_some hwv.symm hwx').head hv
      exact hne (h.isAncestor_antisymm hxu hux)
    have hux : pre u ≤ pre x := hle.trans (lowPoint_le_pre_of_adj hvw hwx hpar)
    exact hne (h.pre_injective (le_antisymm ((h.isAncestor_iff x u).mp hxu).left hux))
  · by_contra hlt
    have hpx : pre x < pre u := lt_of_not_ge hlt
    have hvx : ¬IsAncestor parent v x := fun hvx' ↦
      hpx.not_ge ((h.pre_lt_pre_of_parent_eq_some hv).le.trans
        ((h.isAncestor_iff v x).mp hvx').left)
    obtain ⟨hxv, hne⟩ := h.isAncestor_and_ne_of_adj hvw hvx hwx
    have hxu : IsAncestor parent x u := hxv.of_ne_of_parent_eq_some hne hv
    exact hpx.ne (congrArg pre (hno w x hvw hwx hxu))

/-- For a child `v` of `u`, `lowPoint v < pre u` holds if and only if some edge joins the subtree
of `v` to a proper ancestor of `u`. -/
theorem lowPoint_lt_pre_iff_of_parent_eq_some (h : IsDFSForest G.Adj pre post parent)
    (hv : parent v = some u) :
    lowPoint G pre parent v < pre u ↔
      ∃ w x, IsAncestor parent v w ∧ G.Adj w x ∧ IsAncestor parent x u ∧ x ≠ u := by
  rw [← not_le, h.pre_le_lowPoint_iff hv]
  push Not
  rfl

/-- For a child `v` of `u`, `lowPoint v = pre v` holds if and only if `u – v` is the only edge
between the subtree of `v` and its complement. -/
theorem lowPoint_eq_pre_iff_of_parent_eq_some (h : IsDFSForest G.Adj pre post parent)
    (hv : parent v = some u) :
    lowPoint G pre parent v = pre v ↔
      ∀ w x, IsAncestor parent v w → ¬IsAncestor parent v x → G.Adj w x → w = v ∧ x = u := by
  refine ⟨fun hlow w x hvw hvx hwx ↦ ?_,
    fun honly ↦ lowPoint_eq_pre_iff.mpr fun w x hvw hwx hp ↦ ?_⟩
  · obtain ⟨hxv, hne⟩ := h.isAncestor_and_ne_of_adj hvw hvx hwx
    have hlt : pre x < pre v :=
      lt_of_le_of_ne ((h.isAncestor_iff x v).mp hxv).left (h.pre_injective.ne hne)
    have hpar : parent w = some x := by
      by_contra hne'
      exact hlt.not_ge (hlow ▸ lowPoint_le_pre_of_adj hvw hwx hne')
    have hwv : w = v := by
      by_contra hwv
      exact hvx (hvw.of_ne_of_parent_eq_some (Ne.symm hwv) hpar)
    subst hwv
    exact ⟨rfl, Option.some.inj (hpar.symm.trans hv)⟩
  · by_cases hvx : IsAncestor parent v x
    · exact ((h.isAncestor_iff v x).mp hvx).left
    · obtain ⟨rfl, rfl⟩ := honly w x hvw hvx hwx
      exact absurd hv hp

/-- For a child `v` of `u`, `lowPoint v` is either at most `pre u` or equal to `pre v`. -/
theorem lowPoint_le_pre_or_eq_pre (h : IsDFSForest G.Adj pre post parent)
    (hv : parent v = some u) :
    lowPoint G pre parent v ≤ pre u ∨ lowPoint G pre parent v = pre v := by
  rcases eq_or_lt_of_le (lowPoint_le_pre G pre parent v) with heq | hlt
  · exact .inr heq
  · left
    rcases lowPoint_eq_pre_or_exists_adj G pre parent v with heq | ⟨w, x, hvw, hwx, _, hlow⟩
    · exact absurd heq hlt.ne
    · have hvx : ¬IsAncestor parent v x := fun hvx' ↦
        (hlow ▸ hlt).not_ge ((h.isAncestor_iff v x).mp hvx').left
      obtain ⟨hxv, hne⟩ := h.isAncestor_and_ne_of_adj hvw hvx hwx
      have hxu : IsAncestor parent x u := hxv.of_ne_of_parent_eq_some hne hv
      exact hlow ▸ ((h.isAncestor_iff x u).mp hxu).left

/-- For a child `v` of `u`, `pre u < lowPoint v` holds if and only if `lowPoint v = pre v`. -/
theorem pre_lt_lowPoint_iff (h : IsDFSForest G.Adj pre post parent) (hv : parent v = some u) :
    pre u < lowPoint G pre parent v ↔ lowPoint G pre parent v = pre v := by
  refine ⟨fun hlt ↦ (h.lowPoint_le_pre_or_eq_pre hv).resolve_left hlt.not_ge,
    fun heq ↦ heq ▸ h.pre_lt_pre_of_parent_eq_some hv⟩

/-! ### Root cut-vertex criterion -/

/-- A root of a depth-first forest of `G` is a cut vertex of `G` if and only if it has at least two
distinct children. -/
theorem isCutVertex_iff_of_parent_eq_none (h : IsDFSForest G.Adj pre post parent)
    {u : V} (hu : parent u = none) :
    G.IsCutVertex u ↔ ∃ v w, v ≠ w ∧ parent v = some u ∧ parent w = some u := by
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨fun ⟨a, b, hau, hbu, hab, hall⟩ ↦ ?_, fun ⟨v, w, hvw, hv, hw⟩ ↦ ?_⟩
  · by_contra hno
    push Not at hno
    have hua : IsAncestor parent u a := by
      obtain ⟨p⟩ := hab
      exact (h.isAncestor_iff_of_mem_support_of_parent_eq_none hu p (hall p)).mp .rfl
    have hub : IsAncestor parent u b :=
      (h.isAncestor_iff_reachable_of_parent_eq_none hu).mpr
        ((h.reachable_of_isAncestor hua).trans hab)
    obtain ⟨v, hv, hva⟩ := (isAncestor_iff_eq_or_exists_child.mp hua).resolve_left hau.symm
    obtain ⟨w, hw, hwb⟩ := (isAncestor_iff_eq_or_exists_child.mp hub).resolve_left hbu.symm
    obtain rfl : v = w := by_contra fun hne ↦ hno v w hne hv hw
    obtain ⟨p₁, hp₁⟩ := h.exists_walk_of_isAncestor hva
    obtain ⟨p₂, hp₂⟩ := h.exists_walk_of_isAncestor hwb
    have huq := hall (p₁.reverse.append p₂)
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at huq
    have hvu : IsAncestor parent v u := huq.elim (fun h₁ ↦ (hp₁ u h₁).left) fun h₂ ↦ (hp₂ u h₂).left
    exact (h.pre_lt_pre_of_parent_eq_some hv).not_ge ((h.isAncestor_iff v u).mp hvu).left
  · refine ⟨v, w, fun hvu ↦ (h.pre_lt_pre_of_parent_eq_some hv).ne' (congrArg pre hvu),
      fun hwu ↦ (h.pre_lt_pre_of_parent_eq_some hw).ne' (congrArg pre hwu),
      (h.rel_of_parent_eq_some u v hv).symm.reachable.trans
        (h.rel_of_parent_eq_some u w hw).reachable, fun p ↦ ?_⟩
    obtain ⟨-, x, -, -, -, hxv, hne, hxp⟩ :=
      h.exists_adj_mem_support_of_isAncestor_of_not_isAncestor
        p .rfl (h.not_isAncestor_of_parent_eq_some_of_ne hv hw hvw)
    exact (eq_of_isAncestor_of_parent_eq_none (hxv.of_ne_of_parent_eq_some hne hv) hu) ▸ hxp

end IsDFSForest

end LowPoint

/-! ### Sharpness examples -/

section Examples

/-- Symmetry of the relation is needed for normality (`isAncestor_or_isAncestor_of_adj`): on a
three-vertex directed graph with arcs `0 → 1`, `0 → 2`, and `2 → 1`, the arc `2 → 1` is a cross
arc joining two incomparable children of `0`. -/
example :
    let r : Fin 3 → Fin 3 → Prop := fun a b ↦
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
    let pre : Fin 3 → ℕ := fun | 0 => 0 | 1 => 1 | 2 => 3
    let post : Fin 3 → ℕ := fun | 0 => 5 | 1 => 2 | 2 => 4
    let parent : Fin 3 → Option (Fin 3) := fun | 0 => none | 1 => some 0 | 2 => some 0
    IsDFSForest r pre post parent ∧ r 2 1 ∧
      ¬IsAncestor parent 2 1 ∧ ¬IsAncestor parent 1 2 := by
  intro r pre post parent
  have hforest : IsDFSForest r pre post parent :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨hforest, .inr (.inr ⟨rfl, rfl⟩),
    hforest.not_isAncestor_of_parent_eq_some_of_ne (u := 0) rfl rfl (by decide),
    hforest.not_isAncestor_of_parent_eq_some_of_ne (u := 0) rfl rfl (by decide)⟩

/-- Connectedness is needed for `isTree_fromRel`: on two isolated vertices, the depth-first forest
has two roots and an acyclic but disconnected tree-edge graph. -/
example :
    let pre : Bool → ℕ := fun | false => 0 | true => 2
    let post : Bool → ℕ := fun | false => 1 | true => 3
    let parent : Bool → Option Bool := fun _ ↦ none
    IsDFSForest (⊥ : SimpleGraph Bool).Adj pre post parent ∧
      ¬(SimpleGraph.fromRel fun a b ↦ parent b = some a).IsTree := by
  intro pre post parent
  have hforest : IsDFSForest (⊥ : SimpleGraph Bool).Adj pre post parent :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨hforest, fun ht ↦ ?_⟩
  have hc : (⊥ : SimpleGraph Bool).Connected := hforest.isTree_fromRel_iff.mp ht
  obtain ⟨p⟩ := hc.preconnected false true
  cases p with
  | cons hadj _ => exact hadj.elim

/-- On a single edge `false – true` searched from `false`, excluding the parent edge makes
`lowPoint true = 1 = pre true`, and the hypothesis `parent v = some u` in `pre_le_lowPoint_iff`,
`lowPoint_eq_pre_iff_of_parent_eq_some`, and `pre_lt_lowPoint_iff` cannot be dropped. -/
example :
    let pre : Bool → ℕ := fun | false => 0 | true => 1
    let post : Bool → ℕ := fun | false => 3 | true => 2
    let parent : Bool → Option Bool := fun | false => none | true => some false
    IsDFSForest (⊤ : SimpleGraph Bool).Adj pre post parent ∧
      lowPoint (⊤ : SimpleGraph Bool) pre parent true = 1 ∧
      (pre true ≤ lowPoint (⊤ : SimpleGraph Bool) pre parent true ∧
        ∃ w x, IsAncestor parent true w ∧ (⊤ : SimpleGraph Bool).Adj w x ∧
          IsAncestor parent x true ∧ x ≠ true) ∧
      (lowPoint (⊤ : SimpleGraph Bool) pre parent false = pre false ∧
        ¬pre true < lowPoint (⊤ : SimpleGraph Bool) pre parent false) := by
  intro pre post parent
  have hforest : IsDFSForest (⊤ : SimpleGraph Bool).Adj pre post parent :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hlowT : lowPoint (⊤ : SimpleGraph Bool) pre parent true = 1 :=
    (hforest.lowPoint_eq_pre_iff_of_parent_eq_some (u := false) rfl).mpr fun w x htw htx hadj ↦ by
      cases w <;> cases x
      · exact absurd ((hforest.isAncestor_iff true false).mp htw).left (by decide)
      · exact absurd .rfl htx
      · exact ⟨rfl, rfl⟩
      · exact absurd .rfl htx
  have hlowF : lowPoint (⊤ : SimpleGraph Bool) pre parent false = pre false :=
    hforest.lowPoint_eq_pre_of_parent_eq_none rfl
  refine ⟨hforest, hlowT, ⟨hlowT ▸ le_rfl, true, false, .rfl, by simp,
    isAncestor_of_parent_eq_some rfl, by decide⟩, hlowF, by simp [hlowF, pre]⟩

/-- The root hypothesis `parent u = none` is needed in `isCutVertex_iff_of_parent_eq_none`: on the
path `0 – 1 – 2` searched from `0`, the non-root vertex `1` is a cut vertex with only one child,
while the root `0` has one child and is not a cut vertex. -/
example :
    let G : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun a b ↦
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
    let pre : Fin 3 → ℕ := fun | 0 => 0 | 1 => 1 | 2 => 2
    let post : Fin 3 → ℕ := fun | 0 => 5 | 1 => 4 | 2 => 3
    let parent : Fin 3 → Option (Fin 3) := fun | 0 => none | 1 => some 0 | 2 => some 1
    IsDFSForest G.Adj pre post parent ∧ ¬G.IsCutVertex 0 ∧ G.IsCutVertex 1 ∧
      ¬∃ v w, v ≠ w ∧ parent v = some 1 ∧ parent w = some 1 := by
  intro G pre post parent
  have hforest : IsDFSForest G.Adj pre post parent :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have h0 : ¬G.IsCutVertex 0 := by
    rw [hforest.isCutVertex_iff_of_parent_eq_none (u := 0) rfl]
    rintro ⟨v, w, hne, hv, hw⟩
    fin_cases v <;> fin_cases w <;> simp_all [parent]
  have h1 : G.IsCutVertex 1 := by
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
    have h01 : G.Adj 0 1 := by simp [G]
    have h12 : G.Adj 1 2 := by simp [G]
    refine ⟨0, 2, by decide, by decide, h01.reachable.trans h12.reachable, fun p ↦ ?_⟩
    obtain ⟨d, hd, hf, -⟩ := p.exists_boundary_dart ({0} : Set (Fin 3)) rfl (by decide)
    have hfst : d.fst = 0 := hf
    have hadj : G.Adj 0 d.snd := hfst ▸ d.adj
    have hsnd : d.snd = 1 := by
      generalize d.snd = y at hadj
      fin_cases y <;> simp_all [G]
    exact hsnd ▸ p.dart_snd_mem_support_of_mem_darts hd
  refine ⟨hforest, h0, h1, fun ⟨v, w, hne, hv, hw⟩ ↦ ?_⟩
  fin_cases v <;> fin_cases w <;> simp_all [parent]

/-- On the triangle `K₃` searched from `0`, the back edge `2 – 0` makes `lowPoint 1 = 0` and
`lowPoint 2 = 0` (strictly below `pre 1 = 1` and `pre 2 = 2`). -/
example :
    let pre : Fin 3 → ℕ := fun | 0 => 0 | 1 => 1 | 2 => 2
    let post : Fin 3 → ℕ := fun | 0 => 5 | 1 => 4 | 2 => 3
    let parent : Fin 3 → Option (Fin 3) := fun | 0 => none | 1 => some 0 | 2 => some 1
    IsDFSForest (⊤ : SimpleGraph (Fin 3)).Adj pre post parent ∧
      lowPoint (⊤ : SimpleGraph (Fin 3)) pre parent 1 = 0 ∧
      lowPoint (⊤ : SimpleGraph (Fin 3)) pre parent 2 = 0 := by
  intro pre post parent
  have hforest : IsDFSForest (⊤ : SimpleGraph (Fin 3)).Adj pre post parent :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have h20 : lowPoint (⊤ : SimpleGraph (Fin 3)) pre parent 2 ≤ 0 :=
    lowPoint_le_pre_of_adj (G := ⊤) (pre := pre) (parent := parent) (w := 2) (x := 0) .rfl
      (by decide) (by decide)
  have h10 : lowPoint (⊤ : SimpleGraph (Fin 3)) pre parent 1 ≤ 0 :=
    (hforest.lowPoint_le_of_isAncestor (isAncestor_of_parent_eq_some rfl)).trans h20
  exact ⟨hforest, Nat.eq_zero_of_le_zero h10, Nat.eq_zero_of_le_zero h20⟩

/-- On the path `0 – 1 – 2` searched from the middle vertex `1`, the tree-edge graph is a spanning
tree (`isTree_fromRel`), and the root `1` has two distinct children `0` and `2`, so `1` is a cut
vertex (`isCutVertex_iff_of_parent_eq_none`). -/
example :
    let G : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun a b ↦
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
    let pre : Fin 3 → ℕ := fun | 0 => 1 | 1 => 0 | 2 => 3
    let post : Fin 3 → ℕ := fun | 0 => 2 | 1 => 5 | 2 => 4
    let parent : Fin 3 → Option (Fin 3) := fun | 0 => some 1 | 1 => none | 2 => some 1
    IsDFSForest G.Adj pre post parent ∧
      (SimpleGraph.fromRel fun a b ↦ parent b = some a).IsTree ∧ G.IsCutVertex 1 := by
  intro G pre post parent
  have hforest : IsDFSForest G.Adj pre post parent :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have h01 : G.Adj 0 1 := by simp [G]
  have h12 : G.Adj 1 2 := by simp [G]
  have hconn : G.Connected := ⟨fun a b ↦ by
    fin_cases a <;> fin_cases b
    · exact .refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact .refl _
    · exact h12.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact .refl _⟩
  exact ⟨hforest, hforest.isTree_fromRel hconn,
    (hforest.isCutVertex_iff_of_parent_eq_none (u := 1) rfl).mpr ⟨0, 2, by decide, rfl, rfl⟩⟩

end Examples

end TauCeti
