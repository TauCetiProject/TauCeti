/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Cutting and closing up paths and cycles

This file collects general facts about paths and cycles in a simple graph, complementing Mathlib's
`Mathlib/Combinatorics/SimpleGraph/Paths.lean`.

## Main results

* `SimpleGraph.Walk.InternallyDisjoint`: walks sharing only their common endpoints.
* `SimpleGraph.Walk.interior`: the vertices of a walk other than its two ends, with
  `SimpleGraph.Walk.internallyDisjoint_iff_disjoint_interior` relating it to internal disjointness.
* `SimpleGraph.Walk.exists_mem_support_ne_ne`: a walk between distinct nonadjacent vertices
  visits an internal vertex.
* `SimpleGraph.Walk.IsPath.start_notMem_tail_support`: a path does not return to its start.
* `SimpleGraph.Walk.IsPath.exists_support_eq_cons_append`: the support of a path between distinct
  endpoints splits as `a :: (I ++ [b])` with duplicate-free internal vertices and adjacent
  predecessor and successor sublists.
* `SimpleGraph.Walk.IsCycle.isPath_append_of_append_append`: cutting an arc of positive length
  out of a cycle leaves a path.
* `SimpleGraph.Walk.mem_support_append_of_mem_support_append_append`: the vertices of a closed
  walk outside the interior of such an arc lie on the remaining path.
* `SimpleGraph.Walk.IsPath.cons_mapLe_isCycle`: an ambient edge outside a subgraph closes
  a subgraph path into a cycle.
* `SimpleGraph.Walk.IsPath.isCycle_append_append_reverse`: two paths from a common vertex close
  up with a third path into a cycle.
* `SimpleGraph.Walk.IsPath.isCycle_cons_append_cons_reverse`: two vertex-disjoint paths joined at
  both ends by distinct edges form a cycle.
* `SimpleGraph.Walk.exists_eq_append_of_exists_mem_support`: a walk meeting a finset splits at
  its first vertex in it.
* `SimpleGraph.Walk.exists_eq_append_append_of_countP_lt`: a walk starting in `F` with fewer
  vertices of `T \ F` than of `F` has an arc between consecutive vertices of `F` whose interior
  avoids `T`.
* `SimpleGraph.Walk.IsCycle.exists_eq_append_append`: a cycle with fewer vertices of `T` outside
  `F` than in `F` has an arc between two distinct vertices of `F` whose interior avoids `T`.
* `SimpleGraph.exists_isPath_notMem_support_iff`: every walk avoiding one vertex can be shortened
  to a path avoiding it.
* `SimpleGraph.Walk.IsCycle.exists_isCycle_snd_eq_edges_perm`: a cycle can start with any
  of its edges in either direction, preserving the multiset of edges.
* `SimpleGraph.Walk.IsCycle.internallyDisjoint_reverse_of_append`: the two arcs of a cycle
  written as a concatenation share only their ends.
* `SimpleGraph.Walk.IsCycle.card_support_toFinset`, `SimpleGraph.Walk.IsCycle.isPath_dropUntil`,
  and `SimpleGraph.Walk.IsCycle.exists_two_paths`: basic cardinality and two-arc decomposition
  lemmas for cycles.
* `SimpleGraph.Walk.IsTrail.exists_mem_support_ne_ne_of_two_le_length`: a trail of length at
  least two has an internal vertex.
* `SimpleGraph.Walk.IsPath.isCycle_append_reverse_append_append_reverse`: gluing three paths
  `P₁ : x ⇝ v`, `S : u ⇝ v`, `R₁ : u ⇝ y` (meeting each other only at `u`/`v`, with `u ∉ P₁`
  and `v ∉ R₁`) and a connecting path `p : x ⇝ y` meeting them only at `x`/`y`, of total length
  at least three, forms a cycle.
* `SimpleGraph.Walk.IsPath.append_of_inter`,
  `SimpleGraph.Walk.IsPath.isCycle_append_reverse_of_internallyDisjoint`,
  `SimpleGraph.Walk.IsPath.start_notMem_support_dropUntil`, and
  `SimpleGraph.Walk.IsPath.mem_support_of_forall_length_le_of_adj`: path concatenation, cycle
  formation from internally disjoint paths, drop-until, and longest-path endpoint lemmas.
* `SimpleGraph.Walk.length_takeUntil_add_length_dropUntil`: splitting a walk at an intermediate
  vertex preserves its total length.
* `SimpleGraph.exists_isCycle_forall_isCycle_length_le_length`: an edge-finite graph containing
  a cycle has a longest cycle.
-/

public section

open Finset
open scoped List

universe u

namespace SimpleGraph.Walk

variable {V : Type u} {G : SimpleGraph V}

/-- A path does not return to its start. -/
theorem IsPath.start_notMem_tail_support {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    u ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← cons_tail_support] at h
  exact (List.nodup_cons.1 h).1

/-- An edge of `G` outside a subgraph `F` closes a path in `F` into a cycle in `G`. -/
theorem IsPath.cons_mapLe_isCycle {F : SimpleGraph V} {u v : V} {p : F.Walk v u}
    (hp : p.IsPath) (hle : F ≤ G) (huv : G.Adj u v) (hnot : ¬ F.Adj u v) :
    (Walk.cons huv (p.mapLe hle)).IsCycle := by
  refine (Walk.cons_isCycle_iff _ huv).mpr ⟨hp.mapLe hle, ?_⟩
  rw [Walk.edges_mapLe_eq_edges]
  exact fun he ↦ hnot (p.adj_of_mem_edges he)

section InternallyDisjoint

variable {s t : V} {p q : G.Walk s t}

/-- Two walks from `s` to `t` are *internally disjoint* when they share no vertex other than `s`
and `t`. -/
def InternallyDisjoint (p q : G.Walk s t) : Prop :=
  ∀ v ∈ p.support, v ∈ q.support → v = s ∨ v = t

theorem internallyDisjoint_def :
    p.InternallyDisjoint q ↔ ∀ v ∈ p.support, v ∈ q.support → v = s ∨ v = t :=
  Iff.rfl

theorem InternallyDisjoint.symm (h : p.InternallyDisjoint q) : q.InternallyDisjoint p :=
  fun v hq hp ↦ h v hp hq

theorem internallyDisjoint_comm : p.InternallyDisjoint q ↔ q.InternallyDisjoint p :=
  ⟨.symm, .symm⟩

/-- Two distinct internally disjoint paths form a cycle when one is traversed in reverse. -/
theorem InternallyDisjoint.isCycle_append_reverse (h : p.InternallyDisjoint q) (hp : p.IsPath)
    (hq : q.IsPath) (hpq : p ≠ q) : (p.append q.reverse).IsCycle := by
  refine hp.isCycle_append (Walk.isPath_reverse_iff q |>.2 hq) ?_ ?_
  · rw [List.disjoint_left]
    intro x hxp hxq
    have hxq' : x ∈ q.support := List.mem_of_mem_dropLast (by simpa using hxq)
    obtain hxs | hxt := h x (List.mem_of_mem_tail hxp) hxq'
    · subst x
      exact hp.start_notMem_tail_support hxp
    · subst x
      exact (Walk.isPath_reverse_iff q |>.2 hq).start_notMem_tail_support hxq
  · by_contra hlength
    push Not at hlength
    exact hpq (Walk.eq_of_length_le_one hlength.1 (by simpa using hlength.2))

/-- The two arcs of a cycle written as a concatenation are internally disjoint. -/
theorem IsCycle.internallyDisjoint_reverse_of_append {p : G.Walk s t} {q : G.Walk t s}
    (hc : (p.append q).IsCycle) : p.InternallyDisjoint q.reverse := by
  have hnodup := hc.support_nodup
  rw [tail_support_append, List.nodup_append'] at hnodup
  intro x hxp hxq
  rw [support_reverse, List.mem_reverse] at hxq
  by_contra! hx
  exact hnodup.2.2 ((p.mem_support_iff.mp hxp).resolve_left hx.1)
    ((q.mem_support_iff.mp hxq).resolve_left hx.2)

/-- The two arcs obtained by splitting a cycle at a vertex are internally disjoint walks with the
same endpoints. -/
theorem IsCycle.takeUntil_internallyDisjoint_dropUntil_reverse [DecidableEq V]
    {c : G.Walk s s} (hc : c.IsCycle)
    (ht : t ∈ c.support) :
    (c.takeUntil t ht).InternallyDisjoint (c.dropUntil t ht).reverse :=
  IsCycle.internallyDisjoint_reverse_of_append (by rwa [c.take_spec ht])

/-- A walk between distinct nonadjacent vertices visits a vertex other than its endpoints. -/
theorem exists_mem_support_ne_ne (hst : s ≠ t) (hadj : ¬G.Adj s t) (p : G.Walk s t) :
    ∃ v ∈ p.support, v ≠ s ∧ v ≠ t := by
  cases p with
  | nil => exact absurd rfl hst
  | @cons _ x _ h p => exact ⟨x, by simp, h.ne.symm, fun hxt ↦ hadj (hxt ▸ h)⟩

/-- Pairwise internally disjoint walks between distinct nonadjacent terminals are distinct:
any repeated walk would share an internal vertex with itself. -/
theorem injective_of_pairwise_internallyDisjoint {ι : Type*} {P : ι → G.Walk s t}
    (hdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j))
    (hst : s ≠ t) (hadj : ¬G.Adj s t) : Function.Injective P := by
  intro i j hij
  by_contra hne
  obtain ⟨v, hv, hvs, hvt⟩ := (P i).exists_mem_support_ne_ne hst hadj
  exact (hdisj hne v hv (hij ▸ hv)).elim hvs hvt

/-! ### The interior of a walk -/

section Interior

variable {W : Type*} {H : SimpleGraph W} {x : V}

/-- The *interior* of a walk from `s` to `t` is the set of its vertices other than `s` and `t`. -/
def interior (p : G.Walk s t) : Set V :=
  {y | y ∈ p.support ∧ y ≠ s ∧ y ≠ t}

@[simp]
theorem mem_interior : x ∈ p.interior ↔ x ∈ p.support ∧ x ≠ s ∧ x ≠ t :=
  Iff.rfl

/-- A vertex of a walk is one of its two ends or lies in its interior. -/
theorem mem_support_iff_eq_or_mem_interior :
    x ∈ p.support ↔ x = s ∨ x = t ∨ x ∈ p.interior := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hs : x = s
    · exact .inl hs
    by_cases ht : x = t
    · exact .inr (.inl ht)
    exact .inr (.inr ⟨h, hs, ht⟩)
  · rintro (rfl | rfl | h)
    exacts [p.start_mem_support, p.end_mem_support, h.1]

/-- Two walks with the same ends are internally disjoint exactly when their interiors are
disjoint. -/
theorem internallyDisjoint_iff_disjoint_interior :
    p.InternallyDisjoint q ↔ Disjoint p.interior q.interior := by
  rw [internallyDisjoint_def, Set.disjoint_left]
  refine ⟨fun h y hp hq ↦ (h y hp.1 hq.1).elim hp.2.1 hp.2.2, fun h y hp hq ↦ ?_⟩
  by_contra! hne
  exact h ⟨hp, hne⟩ ⟨hq, hne⟩

@[simp]
theorem interior_nil : (nil : G.Walk s s).interior = ∅ := by
  ext; simp +contextual

@[simp]
theorem interior_toWalk (h : G.Adj s t) : h.toWalk.interior = ∅ := by
  ext; simp; tauto

@[simp]
theorem interior_reverse (p : G.Walk s t) : p.reverse.interior = p.interior := by
  ext; simp [and_comm (a := _ ≠ t)]

/-- An injective homomorphism maps the interior of a walk onto the interior of its image. -/
theorem interior_map {f : G →g H} (hf : Function.Injective f) (p : G.Walk s t) :
    (p.map f).interior = f '' p.interior := by
  ext y
  simp only [mem_interior, support_map, List.mem_map, Set.mem_image]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hzs, hzt⟩
    exact ⟨z, ⟨hz, fun h ↦ hzs (h ▸ rfl), fun h ↦ hzt (h ▸ rfl)⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hzs, hzt⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hf.ne hzs, hf.ne hzt⟩

/-- Extending a walk at both ends by fresh vertices makes its support the interior. -/
theorem interior_cons_concat {a b : V} (ha : G.Adj a s) (hb : G.Adj t b)
    (ha' : a ∉ p.support) (hb' : b ∉ p.support) :
    ((p.cons ha).concat hb).interior = {w | w ∈ p.support} := by
  ext w
  simp only [mem_interior, support_concat, support_cons, List.mem_append, List.mem_cons,
    List.not_mem_nil, Set.mem_ofPred_eq]
  grind

/-- The vertex at a path index is internal exactly when the index is strictly
between zero and the path length. -/
@[simp high]
theorem IsPath.getVert_mem_interior_iff (hp : p.IsPath) {i : ℕ} :
    p.getVert i ∈ p.interior ↔ 0 < i ∧ i < p.length := by
  by_cases hi : i ≤ p.length
  · rw [mem_interior, and_iff_right (p.getVert_mem_support _), Ne, Ne,
      hp.getVert_eq_start_iff hi, hp.getVert_eq_end_iff hi]
    omega
  simp [mem_interior, p.getVert_of_length_le (le_of_not_ge hi), not_lt_of_ge (le_of_not_ge hi)]

/-- The interior of a path of length at least two is the support of the subpath
from its second vertex to its penultimate vertex. -/
theorem IsPath.exists_isSubwalk_interior (hp : p.IsPath)
    (hl : 2 ≤ p.length) :
    ∃ q : G.Walk p.snd p.penultimate, q.IsSubwalk p ∧ p.length = q.length + 2 ∧
      p.interior = {w | w ∈ q.support} := by
  rw [← snd_dropLast_eq_snd (p := p) (by omega)]
  refine ⟨p.dropLast.tail, p.isSubwalk_rfl.dropLast.tail,
    by rw [length_tail, length_dropLast]; omega, ?_⟩
  have hn : ¬p.Nil := not_nil_iff_lt_length.mpr (by omega)
  have hd : ¬p.dropLast.Nil := not_nil_iff_lt_length.mpr (by rw [length_dropLast]; omega)
  have h := hp.support_nodup
  ext w
  rw [mem_interior, Set.mem_ofPred_eq]
  rw [← support_dropLast_concat hn, ← cons_support_tail hd] at h ⊢
  simp only [List.cons_append, List.nodup_cons, List.nodup_append', List.disjoint_singleton,
    List.mem_append, List.mem_singleton] at h
  simp only [List.mem_append, List.mem_cons]
  grind

end Interior

end InternallyDisjoint

/-- Decompose the support of a path `R : G.Walk a b` between distinct endpoints `a ≠ b` as
`a :: (I ++ [b])`, where the internal-vertex list `I` is duplicate-free, contains neither endpoint,
and gives every vertex in `I` both an adjacent predecessor and an adjacent successor in
`R.support`. -/
theorem IsPath.exists_support_eq_cons_append {a b : V} {R : G.Walk a b} (hR : R.IsPath)
    (hab : a ≠ b) :
    ∃ I : List V, R.support = a :: (I ++ [b]) ∧ I.Nodup ∧ (∀ v ∈ I, v ≠ a ∧ v ≠ b) ∧
      (∀ v ∈ I, (∃ u, G.Adj u v ∧ [u, v] <+ R.support) ∧
        (∃ w, G.Adj v w ∧ [v, w] <+ R.support)) := by
  have hRnil : ¬R.Nil := fun h ↦ hab h.eq
  let I := R.tail.support.dropLast
  have hsupp_eq : R.support = a :: (I ++ [b]) := by
    rw [← cons_support_tail hRnil, ← R.tail.dropLast_support_concat]
  have hsupp_nd : (a :: (I ++ [b])).Nodup := hsupp_eq ▸ hR.support_nodup
  refine ⟨I, hsupp_eq, (List.nodup_cons.1 hsupp_nd).2.of_append_left, fun v hvI ↦ ?_,
    fun v hvI ↦ ?_⟩
  · refine ⟨fun h ↦ (List.nodup_cons.1 hsupp_nd).1 (List.mem_append_left _ (h ▸ hvI)), ?_⟩
    rintro rfl
    exact (List.nodup_cons.1 hsupp_nd).2.disjoint hvI (List.mem_singleton_self v)
  · obtain ⟨I₁, I₂, hI_eq⟩ := List.mem_iff_append.1 hvI
    have h₁ : a :: I₁ ≠ [] := List.cons_ne_nil _ _
    have h₂ : (a :: I₁) ++ [v] ≠ [] := by simp
    have h₃ : I₂ ++ [b] ≠ [] := by simp
    have hchain₁ : ((a :: I₁) ++ (v :: (I₂ ++ [b]))).IsChain G.Adj := by
      simpa [hsupp_eq, hI_eq, List.cons_append, List.append_assoc] using R.isChain_adj_support
    have hchain₂ : (((a :: I₁) ++ [v]) ++ (I₂ ++ [b])).IsChain G.Adj := by
      simpa [hsupp_eq, hI_eq, List.cons_append, List.append_assoc] using R.isChain_adj_support
    refine ⟨⟨(a :: I₁).getLast h₁,
      by simpa using hchain₁.rel_getLast_head_of_append h₁ (List.cons_ne_nil _ _), ?_⟩,
      ⟨(I₂ ++ [b]).head h₃, by simpa using hchain₂.rel_getLast_head_of_append h₂ h₃, ?_⟩⟩
    · rw [hsupp_eq, hI_eq]
      have hs₁ : [(a :: I₁).getLast h₁] <+ a :: I₁ :=
        List.singleton_sublist.2 (List.getLast_mem h₁)
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using
        hs₁.append (by simp : [v] <+ v :: (I₂ ++ [b]))
    · rw [hsupp_eq, hI_eq]
      have hs₂ : [(I₂ ++ [b]).head h₃] <+ I₂ ++ [b] := List.singleton_sublist.2 (List.head_mem h₃)
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using
        (by simp : [v] <+ (a :: I₁) ++ [v]).append hs₂

/-- Removing a subwalk of positive length from a cycle leaves a path: if `W₁`, `A`, `W₂` traverse
a cycle in turn and `A` is not trivial, then `W₂` followed by `W₁` is a path. -/
theorem IsCycle.isPath_append_of_append_append {u a b : V} {W₁ : G.Walk u a} {A : G.Walk a b}
    {W₂ : G.Walk b u} (hc : (W₁.append (A.append W₂)).IsCycle) (hA : ¬A.Nil) :
    (W₂.append W₁).IsPath := by
  have hnd := hc.support_nodup
  rw [tail_support_append, tail_support_append] at hnd
  have hbA : b ∈ A.support.tail := end_mem_tail_support hA
  rw [isPath_def, support_append, ← cons_tail_support W₂]
  simp only [List.nodup_append, List.nodup_cons, List.cons_append, List.mem_append] at hnd ⊢
  grind

/-- If `W₁`, `A`, `W₂` traverse a closed walk in turn, then every vertex of it that is not an
interior vertex of `A` lies on `W₂` followed by `W₁`. -/
theorem mem_support_append_of_mem_support_append_append {u a b v : V} {W₁ : G.Walk u a}
    {A : G.Walk a b} {W₂ : G.Walk b u} (hv : v ∈ (W₁.append (A.append W₂)).support)
    (hA : v ∈ A.support → v = a ∨ v = b) : v ∈ (W₂.append W₁).support := by
  rw [mem_support_append_iff, mem_support_append_iff] at hv
  rw [mem_support_append_iff]
  obtain hv | hv | hv := hv
  · exact .inr hv
  · obtain rfl | rfl := hA hv
    exacts [.inr W₁.end_mem_support, .inl W₂.start_mem_support]
  · exact .inl hv

/-- Two paths `P` and `Q` from `x` to distinct vertices `a` and `b`, sharing only `x`, close up
with a path `R` from `b` to `a` meeting them only at `a` and `b` into a cycle. -/
theorem IsPath.isCycle_append_append_reverse {x a b : V} {P : G.Walk x a} {Q : G.Walk x b}
    {R : G.Walk b a} (hP : P.IsPath) (hQ : Q.IsPath) (hR : R.IsPath) (hab : a ≠ b)
    (hPQ : ∀ v ∈ P.support, v ∈ Q.support → v = x)
    (hPR : ∀ v ∈ P.support, v ∈ R.support → v = a)
    (hQR : ∀ v ∈ Q.support, v ∈ R.support → v = b) :
    ((Q.append R).append P.reverse).IsCycle := by
  have hp : (Q.append R).IsPath := by
    refine (isPath_append _ _).2 ⟨hQ, hR.tail, fun v hvQ hvR ↦ ?_⟩
    exact hR.start_notMem_tail_support (hQR v hvQ (List.mem_of_mem_tail hvR) ▸ hvR)
  have hq : P.reverse.IsPath := hP.reverse
  refine hp.isCycle_append hq (fun v hvp hvq ↦ ?_) (.inl ?_)
  · have hvx : v ≠ x := fun hvx ↦ hp.start_notMem_tail_support (hvx ▸ hvp)
    have hva : v ≠ a := fun hva ↦ hq.start_notMem_tail_support (hva ▸ hvq)
    have hvP : v ∈ P.support := by simpa using List.mem_of_mem_tail hvq
    rcases (mem_support_append_iff _ _).1 (List.mem_of_mem_tail hvp) with hv | hv
    exacts [hvx (hPQ v hvP hv), hva (hPR v hvP hv)]
  · have hxR : x ∉ R.support := fun h ↦
      hab ((hPR x P.start_mem_support h).symm.trans (hQR x Q.start_mem_support h))
    have h₁ : Q.length ≠ 0 := fun h0 ↦ hxR (eq_of_length_eq_zero h0 ▸ R.start_mem_support)
    have h₂ : R.length ≠ 0 := fun h0 ↦ hab (eq_of_length_eq_zero h0).symm
    rw [length_append]
    omega

/-- Two vertex-disjoint paths `P` from `x` to `y` and `Q` from `x'` to `y'`, joined by distinct
edges `s(x, x')` and `s(y', y)`, close up into a cycle through both edges. -/
theorem IsPath.isCycle_cons_append_cons_reverse {x x' y y' : V} {P : G.Walk x y}
    {Q : G.Walk x' y'} (hP : P.IsPath) (hQ : Q.IsPath) (hPQ : P.support.Disjoint Q.support)
    (hx : G.Adj x x') (hy : G.Adj y' y) (hxy : s(x, x') ≠ s(y', y)) :
    (cons hx (Q.append (cons hy P.reverse))).IsCycle := by
  rw [cons_isCycle_iff, isPath_append, edges_append, List.mem_append, edges_cons, List.mem_cons,
    edges_reverse, List.mem_reverse]
  refine ⟨⟨hQ, by simpa using hP, by simpa using hPQ.symm⟩, ?_⟩
  rintro (h | h | h)
  · exact hPQ P.start_mem_support (Q.fst_mem_support_of_mem_edges h)
  · exact hxy h
  · exact hPQ (P.snd_mem_support_of_mem_edges h) Q.start_mem_support

/-- A walk meeting a set `F` splits at its first vertex `b` in `F`: the first part has `b` as its
only vertex in `F`, occurring once. -/
theorem exists_eq_append_of_exists_mem_support [DecidableEq V] (F : Finset V) {v w : V}
    (W : G.Walk v w) (h : ∃ y ∈ W.support, y ∈ F) :
    ∃ (b : V) (B : G.Walk v b) (W₂ : G.Walk b w), W = B.append W₂ ∧ b ∈ F ∧
      (∀ y ∈ B.support, y ≠ b → y ∉ F) ∧ B.support.countP (· ∈ F) = 1 := by
  induction W with
  | nil =>
    obtain ⟨y, hy, hyF⟩ := h
    rw [support_nil, List.mem_singleton] at hy
    subst hy
    exact ⟨_, nil, nil, rfl, hyF, by simp, by simp [hyF]⟩
  | @cons v v' w hadj W ih =>
    by_cases hv : v ∈ F
    · exact ⟨v, nil, cons hadj W, rfl, hv, by simp, by simp [hv]⟩
    obtain ⟨y, hy, hyF⟩ := h
    rw [support_cons, List.mem_cons] at hy
    obtain ⟨b, B, W₂, rfl, hb, hBF, hBc⟩ :=
      ih ⟨y, hy.resolve_left (by rintro rfl; exact hv hyF), hyF⟩
    refine ⟨b, cons hadj B, W₂, rfl, hb, fun y hy hyb ↦ ?_, by simp [hv, hBc]⟩
    rw [support_cons, List.mem_cons] at hy
    obtain rfl | hy := hy
    exacts [hv, hBF y hy hyb]

/-- Let `W` be a walk starting in `F`, with fewer vertices of `T \ F` than of `F` after its start,
counted with multiplicity. Then some subwalk `A` of `W` of positive length runs between two
vertices of `F`, has its end as its only vertex in `F` after its start, and has no vertex of `T`
other than its ends. -/
theorem exists_eq_append_append_of_countP_lt [DecidableEq V] (F T : Finset V) {u w : V}
    (W : G.Walk u w) (hu : u ∈ F)
    (hW : W.support.tail.countP (· ∈ T \ F) < W.support.tail.countP (· ∈ F)) :
    ∃ (a b : V) (W₁ : G.Walk u a) (A : G.Walk a b) (W₂ : G.Walk b w),
      W = W₁.append (A.append W₂) ∧ a ∈ F ∧ b ∈ F ∧ ¬A.Nil ∧
      A.support.tail.countP (· ∈ F) = 1 ∧ ∀ y ∈ A.support, y ≠ a → y ≠ b → y ∉ T := by
  induction hn : W.length using Nat.strongRec generalizing u with
  | ind n ih =>
  cases W with
  | nil => simp at hW
  | cons hadj W' =>
    obtain ⟨y, hy, hyF⟩ := List.countP_pos_iff.1 (hW.trans_le' (Nat.zero_le _))
    obtain ⟨b, B, W₂, rfl, hb, hBF, hBc⟩ :=
      exists_eq_append_of_exists_mem_support F W' ⟨y, by simpa using hy, by simpa using hyF⟩
    by_cases hT : ∃ y ∈ B.support, y ≠ b ∧ y ∈ T
    · -- The first arc meets `T`, so the rest of the walk still satisfies the counting hypothesis.
      obtain ⟨y, hy, hyb, hyT⟩ := hT
      have hTB : 0 < B.support.countP (· ∈ T \ F) :=
        List.countP_pos_iff.2 ⟨y, hy, by simpa [hBF y hy hyb] using hyT⟩
      simp only [support_cons, List.tail_cons, support_append, List.countP_append] at hW
      obtain ⟨a', b', W₁, A, W₂', rfl, ha', hb', hA, hAc, hAi⟩ :=
        ih W₂.length (by rw [← hn, length_cons, length_append]; omega) W₂ hb (by omega) rfl
      exact ⟨a', b', (cons hadj B).append W₁, A, W₂', by simp [append_assoc], ha', hb', hA, hAc,
        hAi⟩
    · push Not at hT
      refine ⟨u, b, nil, cons hadj B, W₂, rfl, hu, hb, not_nil_cons, by simpa using hBc,
        fun y hy hyu hyb ↦ ?_⟩
      rw [support_cons, List.mem_cons] at hy
      exact hT y (hy.resolve_left hyu) hyb

/-- Let `F` be a set of at least two vertices of a cycle `c` starting in `F`, with fewer vertices
of `T` outside `F` than vertices in `F`. Then `c` has an arc between two distinct vertices of `F`
whose interior avoids `T`. -/
theorem IsCycle.exists_eq_append_append [DecidableEq V] {F T : Finset V} {r : V}
    {c : G.Walk r r} (hc : c.IsCycle) (hr : r ∈ F) (hF : ∀ v ∈ F, v ∈ c.support)
    (hF2 : 2 ≤ #F) (hTF : #(T \ F) < #F) :
    ∃ (a b : V) (W₁ : G.Walk r a) (A : G.Walk a b) (W₂ : G.Walk b r),
      c = W₁.append (A.append W₂) ∧ a ∈ F ∧ b ∈ F ∧ a ≠ b ∧ ¬A.Nil ∧
      ∀ y ∈ A.support, y ≠ a → y ≠ b → y ∉ T := by
  -- Counted along the tail of the support, each vertex of `c` occurs exactly once.
  have hcount (s : Finset V) : c.support.tail.countP (· ∈ s) = #(s.filter (· ∈ c.support)) := by
    rw [← hc.support_nodup.card_eq_countP]
    congr 1
    ext v
    have := c.end_mem_tail_support hc.not_nil
    have hv := List.mem_cons (a := v) (b := r) (l := c.support.tail)
    rw [cons_tail_support] at hv
    simp only [mem_filter, List.mem_toFinset]
    grind
  have hcF : c.support.tail.countP (· ∈ F) = #F := by rw [hcount, filter_true_of_mem hF]
  obtain ⟨a, b, W₁, A, W₂, rfl, ha, hb, hA, hAc, hAi⟩ :=
    exists_eq_append_append_of_countP_lt F T c hr <| by
      rw [hcF, hcount]
      exact (card_filter_le _ _).trans_lt hTF
  refine ⟨a, b, W₁, A, W₂, rfl, ha, hb, ?_, hA, hAi⟩
  -- The arc joins distinct vertices: otherwise it would be the whole cycle, meeting `F` once.
  rintro rfl
  have hnd := hc.support_nodup
  rw [tail_support_append, tail_support_append] at hnd
  have haA : a ∈ A.support.tail := end_mem_tail_support hA
  have hW₁ : W₁.Nil := by
    by_contra hW₁
    exact List.disjoint_of_nodup_append hnd (end_mem_tail_support hW₁) (List.mem_append_left _ haA)
  obtain rfl := hW₁.eq
  have hW₂ : W₂.Nil := by
    by_contra hW₂
    exact List.disjoint_of_nodup_append hnd.of_append_right haA (end_mem_tail_support hW₂)
  rw [tail_support_append, tail_support_append, List.countP_append, List.countP_append, hAc,
    nil_iff_support_eq.1 hW₁, nil_iff_support_eq.1 hW₂] at hcF
  simp only [List.tail_cons, List.countP_nil] at hcF
  omega

/-- The support of a cycle has as many vertices as the cycle has edges. -/
theorem IsCycle.card_support_toFinset [DecidableEq V] {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    #c.support.toFinset = c.length := by
  have h := hc.support_nodup
  have hlen : c.support.tail.length = c.length := by
    rw [List.length_tail, length_support]
    omega
  rw [← hlen, ← List.toFinset_card_of_nodup h]
  congr 1
  rw [← List.cons_head_tail (support_ne_nil c)]
  rw [List.toFinset_cons, head_support, List.tail_cons,
    Finset.insert_eq_of_mem (List.mem_toFinset.2 (c.end_mem_tail_support hc.not_nil))]

/-- The arc of a cycle from a vertex on it other than the base back to the base is a path. -/
theorem IsCycle.isPath_dropUntil [DecidableEq V] {u v : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hv : v ∈ c.support) (huv : u ≠ v) : (c.dropUntil v hv).IsPath := by
  have hc' : ((c.takeUntil v hv).append (c.dropUntil v hv)).IsCycle := by
    rwa [take_spec]
  exact hc'.isPath_of_append_right (not_nil_of_ne huv)

/-- Splitting a walk at an intermediate vertex preserves its total length. -/
theorem length_takeUntil_add_length_dropUntil [DecidableEq V] {u v w : V}
    (p : G.Walk u v) (hw : w ∈ p.support) :
    (p.takeUntil w hw).length + (p.dropUntil w hw).length = p.length := by
  rw [← length_append, take_spec]

/-- A cycle containing the edge `s(x, y)` can be traversed starting with the step from `x`
to `y`, with the same edges up to permutation. -/
theorem IsCycle.exists_isCycle_snd_eq_edges_perm {u x y : V} {c : G.Walk u u} (hc : c.IsCycle)
    (he : s(x, y) ∈ c.edges) :
    ∃ d : G.Walk x x, d.IsCycle ∧ d.snd = y ∧ d.edges.Perm c.edges := by
  classical
  have hx := c.fst_mem_support_of_mem_edges he
  have hr := hc.rotate hx
  have hp := (c.rotate_edges x hx).perm
  -- After rotation the chosen edge is either the first step or the last one.
  rcases hr.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges
      (hp.mem_iff.mpr he) with h | h
  · exact ⟨_, hr, h.symm, hp⟩
  · refine ⟨_, hr.reverse, by rw [snd_reverse, h], ?_⟩
    rwa [edges_reverse, List.reverse_perm']

/-- A cycle through two distinct vertices splits into two paths between them whose lengths add up
to the length of the cycle, and which together contain every vertex of the cycle. -/
theorem IsCycle.exists_two_paths {u x y : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hx : x ∈ c.support) (hy : y ∈ c.support) (hxy : x ≠ y) :
    ∃ P Q : G.Walk x y, P.IsPath ∧ Q.IsPath ∧ P.length + Q.length = c.length ∧
      (∀ z ∈ P.support, z ∈ c.support) ∧ (∀ z ∈ Q.support, z ∈ c.support) ∧
      (∀ z ∈ c.support, z ∈ P.support ∨ z ∈ Q.support) ∧
      P.InternallyDisjoint Q := by
  classical
  let c' := c.rotate x hx
  have hc' : c'.IsCycle := hc.rotate hx
  have hy' : y ∈ c'.support := (mem_support_rotate_iff c x hx).2 hy
  have hlen : c'.length = c.length := length_rotate c x hx
  refine ⟨c'.takeUntil y hy', (c'.dropUntil y hy').reverse, hc'.isPath_takeUntil hy',
    (isPath_reverse_iff _).2 (hc'.isPath_dropUntil hy' hxy), ?_, ?_, ?_, ?_, ?_⟩
  · rw [length_reverse, length_takeUntil_add_length_dropUntil, hlen]
  · intro z hz
    exact (mem_support_rotate_iff c x hx).1 (support_takeUntil_subset_support c' hy' hz)
  · intro z hz
    rw [support_reverse, List.mem_reverse] at hz
    exact (mem_support_rotate_iff c x hx).1 (support_dropUntil_subset_support c' hy' hz)
  · intro z hz
    have hz' : z ∈ ((c'.takeUntil y hy').append (c'.dropUntil y hy')).support := by
      rw [take_spec]
      exact (mem_support_rotate_iff c x hx).2 hz
    rw [mem_support_append_iff] at hz'
    rcases hz' with h | h
    · exact .inl h
    · exact .inr (by rwa [support_reverse, List.mem_reverse])
  · exact hc'.takeUntil_internallyDisjoint_dropUntil_reverse hy'

/-- Two paths meeting only at their common endpoint concatenate to a path. -/
theorem IsPath.append_of_inter {a b c : V} {p : G.Walk a b} {q : G.Walk b c}
    (hp : p.IsPath) (hq : q.IsPath) (h : ∀ w ∈ p.support, w ∈ q.support → w = b) :
    (p.append q).IsPath := by
  rw [isPath_append]
  refine ⟨hp, hq.tail, ?_⟩
  rw [List.disjoint_left]
  intro w hw hw'
  have hwq : w ∈ q.support := List.mem_of_mem_tail hw'
  have := h w hw hwq
  subst this
  exact hq.start_notMem_tail_support hw'

/-- A trail of length at least two has an internal vertex. -/
theorem IsTrail.exists_mem_support_ne_ne_of_two_le_length {u v : V} {P : G.Walk u v}
    (hP : P.IsTrail) (h : 2 ≤ P.length) : ∃ x ∈ P.support, x ≠ u ∧ x ≠ v := by
  cases P with
  | nil => simp at h
  | cons h₁ q =>
    cases q with
    | nil => simp at h
    | cons h₂ r =>
      rename_i x y
      by_cases hxv : x = v
      · subst hxv
        refine ⟨y, by simp, ?_, h₂.ne'⟩
        rintro rfl
        have hnd := hP.edges_nodup
        simp only [edges_cons, List.nodup_cons] at hnd
        exact hnd.1 (by simp [Sym2.eq_swap])
      · exact ⟨x, by simp, h₁.ne', hxv⟩

/-- Two internally disjoint paths from `u` to `v` of total length at least three form a cycle. -/
theorem IsPath.isCycle_append_reverse_of_internallyDisjoint {u v : V} {P Q : G.Walk u v}
    (hP : P.IsPath) (hQ : Q.IsPath)
    (hint : P.InternallyDisjoint Q) (hlen : 3 ≤ P.length + Q.length) :
    (P.append Q.reverse).IsCycle := by
  refine hint.isCycle_append_reverse hP hQ ?_
  rintro rfl
  by_cases h2 : 2 ≤ P.length
  · obtain ⟨x, hx, hxu, hxv⟩ := hP.isTrail.exists_mem_support_ne_ne_of_two_le_length h2
    exact (internallyDisjoint_def.1 hint x hx hx).elim hxu hxv
  · omega

/-- Gluing a path `P₁ : x ⇝ v`, the reverse of `S : u ⇝ v`, a path `R₁ : u ⇝ y`, and the
reverse of a connecting path `p : x ⇝ y` produces a cycle, provided `u ∉ P₁.support`,
`v ∉ R₁.support`, the three arcs meet each other only at `u` or `v`, `p` meets the three arcs
only at its endpoints `x` or `y`, and the total length is at least three. -/
theorem IsPath.isCycle_append_reverse_append_append_reverse {u v x y : V}
    {P₁ : G.Walk x v} {S : G.Walk u v} {R₁ : G.Walk u y} {p : G.Walk x y}
    (hP₁ : P₁.IsPath) (hS : S.IsPath) (hR₁ : R₁.IsPath) (hp : p.IsPath)
    (huP₁ : u ∉ P₁.support) (hvR₁ : v ∉ R₁.support)
    (hP₁S : ∀ w ∈ P₁.support, w ∈ S.support → w = u ∨ w = v)
    (hP₁R₁ : ∀ w ∈ P₁.support, w ∈ R₁.support → w = u ∨ w = v)
    (hSR₁ : ∀ w ∈ S.support, w ∈ R₁.support → w = u ∨ w = v)
    (hpclean : ∀ w ∈ p.support,
      w ∈ P₁.support ∨ w ∈ S.support ∨ w ∈ R₁.support → w = x ∨ w = y)
    (hlen : 3 ≤ P₁.length + S.length + R₁.length + p.length) :
    (((P₁.append S.reverse).append R₁).append p.reverse).IsCycle := by
  have hA : (P₁.append S.reverse).IsPath :=
    hP₁.append_of_inter ((isPath_reverse_iff _).2 hS) fun w hw1 hw2 ↦ by
      rw [support_reverse, List.mem_reverse] at hw2
      exact (hP₁S w hw1 hw2).resolve_left fun h ↦ huP₁ (h ▸ hw1)
  have hZ : ((P₁.append S.reverse).append R₁).IsPath :=
    hA.append_of_inter hR₁ fun w hw1 hw2 ↦ by
      rw [mem_support_append_iff] at hw1
      rcases hw1 with hwP | hwS
      · exact (hP₁R₁ w hwP hw2).elim (fun h ↦ (huP₁ (h ▸ hwP)).elim)
          (fun h ↦ (hvR₁ (h ▸ hw2)).elim)
      · rw [support_reverse, List.mem_reverse] at hwS
        exact (hSR₁ w hwS hw2).resolve_right fun h ↦ hvR₁ (h ▸ hw2)
  refine hZ.isCycle_append_reverse_of_internallyDisjoint hp
    (internallyDisjoint_def.2 fun w hwZ hwp ↦ ?_) ?_
  · refine hpclean w hwp ?_
    rw [mem_support_append_iff, mem_support_append_iff,
      support_reverse, List.mem_reverse] at hwZ
    tauto
  · simp only [length_append, length_reverse]
    omega

/-- A vertex of the arc of a path after a vertex `x ≠ a` is not the start `a` of the path. -/
theorem IsPath.start_notMem_support_dropUntil [DecidableEq V] {a b x : V} {P : G.Walk a b}
    (hP : P.IsPath) (hx : x ∈ P.support) (hxa : x ≠ a) : a ∉ (P.dropUntil x hx).support :=
  fun ha ↦ (P.take_spec hx ▸ hP).ne_of_mem_support_of_append hxa.symm
    (P.takeUntil x hx).start_mem_support ha rfl

/-- A neighbour `x` of the first vertex `u` of a path `p : G.Walk u v` lies on `p` whenever
every path from `x` to `v` has length at most `p.length`. -/
theorem IsPath.mem_support_of_forall_length_le_of_adj {u v x : V} {p : G.Walk u v} (hp : p.IsPath)
    (hmax : ∀ q : G.Walk x v, q.IsPath → q.length ≤ p.length) (hadj : G.Adj x u) :
    x ∈ p.support := by
  by_contra hx
  have hle := hmax _ ((cons_isPath_iff hadj p).mpr ⟨hp, hx⟩)
  rw [length_cons] at hle
  omega

end SimpleGraph.Walk

namespace SimpleGraph

variable {V : Type u} {G : SimpleGraph V} {s t : V}

/-- A walk avoiding a vertex can be shortened to a path avoiding that vertex. -/
theorem exists_isPath_notMem_support_iff {x : V} :
    (∃ p : G.Walk s t, p.IsPath ∧ x ∉ p.support) ↔ ∃ p : G.Walk s t, x ∉ p.support := by
  classical
  constructor
  · rintro ⟨p, -, hp⟩
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨p.bypass, p.bypass_isPath, fun hx ↦ hp (p.support_bypass_subset_support hx)⟩

/-- Extending a path by one edge cannot return to the endpoint of its predecessor. -/
theorem Walk.IsPath.end_ne_of_concat_eq {u v w x : V} {p : G.Walk u v}
    {r : G.Walk u x} {h : G.Adj v w} {k : G.Adj x v}
    (hp : (p.concat h).IsPath) (hr : r.concat k = p) : w ≠ x := by
  intro he
  have hn := (Walk.isPath_concat h).1 hp
  apply hn.2
  rw [he, ← hr, Walk.support_concat]
  simp

/-- Paths from the same start whose one-edge extensions are equal have equal endpoints
and are equal as dependent pairs. -/
theorem Path.sigma_eq_of_concat_eq {u v w z : V} (p : G.Path u v) (q : G.Path u w)
    {h : G.Adj v z} {k : G.Adj w z} (he : p.val.concat h = q.val.concat k) :
    (⟨v, p⟩ : Σ t, G.Path u t) = ⟨w, q⟩ := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  obtain ⟨rfl, hpq⟩ := Walk.concat_inj he
  have heq : p = q := by simpa using hpq
  subst q
  rfl

/-- An edge-finite graph with a cycle has a longest cycle. -/
theorem exists_isCycle_forall_isCycle_length_le_length [Finite G.edgeSet]
    (h : ∃ (u : V) (c : G.Walk u u), c.IsCycle) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧
      ∀ (w : V) (d : G.Walk w w), d.IsCycle → d.length ≤ c.length := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = n
  obtain ⟨u₀, c₀, hc₀⟩ := h
  obtain ⟨u, c, hc, hlen⟩ := Nat.findGreatest_spec (P := P) (m := c₀.length)
    hc₀.isTrail.length_le_ncard_edgeSet ⟨u₀, c₀, hc₀, rfl⟩
  refine ⟨u, c, hc, fun w d hd ↦ ?_⟩
  rw [hlen]
  exact Nat.le_findGreatest hd.isTrail.length_le_ncard_edgeSet ⟨w, d, hd, rfl⟩

end SimpleGraph
