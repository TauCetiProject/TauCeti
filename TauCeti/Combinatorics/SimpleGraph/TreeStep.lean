/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.RootedForest

/-!
# Moving the root of a spanning tree connects all rooted spanning trees

A rooted spanning tree `(r, T)` of a graph `G` moves along an edge `s(r, r')` of `G`: its root
becomes `r'` and its tree `SimpleGraph.treeStep T r r'`, which gains the edge `s(r, r')` and loses
the first edge of the path of `T` from `r'` to `r`. This file proves that these moves lead from
every rooted spanning tree of `G` to every other one
(`SimpleGraph.reflTransGen_treeStep`). For the random walk of a network this is the irreducibility
of the rooted-tree chain, and hence the uniqueness of its invariant law.

The root moves freely along the edges of the tree `T`, which such moves do not change. Moving it
across an edge outside `T` exchanges two edges with a common endpoint. An exchange of two edges
without a common endpoint is a composition of such moves: the edge to be deleted is pushed along a
path of the tree. Finally any spanning tree is reached from any other by exchanging one edge at a
time.

## Main results

* `SimpleGraph.reflTransGen_treeStep`: moves of the root along edges of `G` lead from any rooted
  spanning tree of `G` to any other.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §4.4, Exercise 4.11.
-/

public section

open Finset Relation

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

variable (G) in
/-- One move of the root of a rooted spanning tree along an edge of `G`. -/
private abbrev RootMove (p q : V × Finset (Sym2 V)) : Prop :=
  G.Adj p.1 q.1 ∧ q.2 = treeStep p.2 p.1 q.1

/-- The root of a spanning tree can be moved to any vertex without changing the tree, by moving it
along the edges of the tree. -/
private theorem reflTransGen_rootMove_same {T : Finset (Sym2 V)} (hT : T ∈ G.spanningTrees)
    (x y : V) : ReflTransGen G.RootMove (x, T) (y, T) := by
  have h := (mem_spanningTrees.1 hT).2.connected.preconnected x y
  rw [reachable_iff_reflTransGen] at h
  refine h.lift (fun v => (v, T)) fun u v huv => ?_
  have he : s(u, v) ∈ T := ((fromEdgeSet_adj _).1 huv).1
  exact ⟨adj_of_mk_mem_spanningTrees hT he, (treeStep_of_mk_mem hT he).symm⟩

/-- Moves of the root exchange an edge `s(w, v)` of the tree for an edge `s(u, v)` of `G` with the
same endpoint `v`, when this gives a spanning tree. -/
private theorem reflTransGen_rootMove_insert_erase {T : Finset (Sym2 V)}
    (hT : T ∈ G.spanningTrees) {u v w : V} (hw : s(w, v) ∈ T)
    (huw : (fromEdgeSet ((T.erase s(w, v) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable u w)
    (huv : G.Adj u v) (x y : V) :
    ReflTransGen G.RootMove (x, T) (y, insert s(u, v) (T.erase s(w, v))) := by
  have hstep := treeStep_eq_insert_erase hT hw huw
  have hT' := hstep ▸ treeStep_mem_spanningTrees hT huv
  exact ((reflTransGen_rootMove_same hT x u).tail ⟨huv, hstep.symm⟩).trans
    (reflTransGen_rootMove_same hT' v y)

/-- Moves of the root exchange two edges `s(a, b)` and `s(a, b')` of `G` with a common endpoint that
join the two trees of a forest `F`. -/
private theorem reflTransGen_rootMove_insert_insert {F : Finset (Sym2 V)} {a b b' : V}
    (hF : F ∈ G.rootedForests {a, b}) (hab : G.Adj a b)
    (hb : (fromEdgeSet (F : Set (Sym2 V))).Reachable b b') (hab' : G.Adj a b') (x y : V) :
    ReflTransGen G.RootMove (x, insert s(a, b) F) (y, insert s(a, b') F) := by
  have hbF := notMem_of_mem_rootedForests_pair hF hab.ne
  have hba : s(b, a) = s(a, b) := Sym2.eq_swap
  have h := reflTransGen_rootMove_insert_erase (insert_mem_spanningTrees hF hab) (u := b') (v := a)
    (w := b) (by simp [hba]) (by rw [hba, erase_insert hbF]; exact hb.symm) hab'.symm x y
  rwa [hba, erase_insert hbF, Sym2.eq_swap (a := b')] at h

/-- A walk of the graph of `F` that does not use the edge `f` is a walk of the graph of every edge
set containing the other edges of `F`. -/
private theorem mem_edgeSet_of_erase_subset {F S : Finset (Sym2 V)} {f : Sym2 V}
    (hS : F.erase f ⊆ S) {u v : V} {w : (fromEdgeSet (F : Set (Sym2 V))).Walk u v}
    (hw : f ∉ w.edges) : ∀ e ∈ w.edges, e ∈ (fromEdgeSet (S : Set (Sym2 V))).edgeSet := by
  intro e he
  have heF := w.edges_subset_edgeSet he
  rw [edgeSet_fromEdgeSet] at heF ⊢
  exact ⟨hS (mem_erase.2 ⟨fun h => hw (h ▸ he), heF.1⟩), heF.2⟩

/-- Moves of the root exchange the edge `s(a, b)` of the tree
`(F ∪ {s(a, b), s(a', b')}) ∖ {s(a₁, a)}` for the edge `s(a₁, a)` of `F`. -/
private theorem reflTransGen_rootMove_restore {F : Finset (Sym2 V)} {a a₁ a' b b' : V}
    (hfF : s(a₁, a) ∈ F) (hbF : s(a, b) ∉ F) (hne : s(a', b') ≠ s(a, b)) (haa₁ : G.Adj a₁ a)
    (hT : insert s(a', b') ((insert s(a, b) F).erase s(a₁, a)) ∈ G.spanningTrees)
    (h : (fromEdgeSet ((insert s(a', b') (F.erase s(a₁, a)) : Finset (Sym2 V)) :
      Set (Sym2 V))).Reachable a₁ b) (x y : V) :
    ReflTransGen G.RootMove (x, insert s(a', b') ((insert s(a, b) F).erase s(a₁, a)))
      (y, insert s(a', b') F) := by
  have hba : s(b, a) = s(a, b) := Sym2.eq_swap
  have herase : (insert s(a', b') ((insert s(a, b) F).erase s(a₁, a))).erase s(b, a) =
      insert s(a', b') (F.erase s(a₁, a)) := by
    ext e
    simp only [hba, mem_insert, mem_erase]
    grind
  have h' := reflTransGen_rootMove_insert_erase hT (u := a₁) (v := a) (w := b)
    (by simp only [hba, mem_insert, mem_erase]; grind) (herase ▸ h) haa₁ x y
  rwa [herase, insert_comm, insert_erase hfF] at h'

/-- Moves of the root exchange any two edges `s(a, b)` and `s(a', b')` of `G` joining the two trees
of a forest `F`: the edge `s(a, b)` moves along the path `p` of `F` from `a` to `a'`. -/
private theorem reflTransGen_rootMove_of_isPath {F : Finset (Sym2 V)} {a a' b b' : V}
    (hF : F ∈ G.rootedForests {a, b}) (hab : G.Adj a b)
    (p : (fromEdgeSet (F : Set (Sym2 V))).Walk a a') (hp : p.IsPath)
    (hb : (fromEdgeSet (F : Set (Sym2 V))).Reachable b b') (hab' : G.Adj a' b') (x y : V) :
    ReflTransGen G.RootMove (x, insert s(a, b) F) (y, insert s(a', b') F) := by
  induction hn : p.length generalizing F a b x y with
  | zero =>
    obtain rfl := p.eq_of_length_eq_zero hn
    exact reflTransGen_rootMove_insert_insert hF hab hb hab' x y
  | succ n ih =>
    cases p with
    | nil => simp at hn
    | @cons _ a₁ _ h q =>
    obtain ⟨hq, haq⟩ := (Walk.cons_isPath_iff h q).1 hp
    have hT := insert_mem_spanningTrees hF hab
    have hbF := notMem_of_mem_rootedForests_pair hF hab.ne
    have hsep := reachable_iff_not_reachable_of_mem_rootedForests_pair hF hab.ne
    have hfF : s(a₁, a) ∈ F := Sym2.eq_swap ▸ ((fromEdgeSet_adj _).1 h).1
    have haa₁ : G.Adj a₁ a := adj_of_mk_mem_spanningTrees hT (mem_insert_of_mem hfF)
    -- Neither the path `q` from `a₁` to `a'` nor a walk `r` from `b` to `b'` uses `s(a₁, a)`, so
    -- both stay walks when this edge is deleted.
    obtain ⟨r⟩ := hb
    have hqa : s(a₁, a) ∉ q.edges := fun he => haq (q.snd_mem_support_of_mem_edges he)
    have hra : s(a₁, a) ∉ r.edges := fun he =>
      (hsep a).1 .rfl (r.takeUntil a (r.snd_mem_support_of_mem_edges he)).reachable.symm
    have hne : s(a', b') ≠ s(a, b) := fun he => by
      rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [haq q.end_mem_support, (hsep a').1 (q.reachable.symm.trans h.symm.reachable) .rfl]
    -- Exchange `s(a₁, a)` for `s(a', b')` in the tree `F ∪ {s(a, b)}`, by induction.
    set F₁ := (insert s(a, b) F).erase s(a₁, a) with hF₁
    have hF₁F : F₁ ∈ G.rootedForests {a₁, a} :=
      erase_mem_rootedForests_pair hT (mem_insert_of_mem hfF)
    have hsub : F.erase s(a₁, a) ⊆ F₁ := erase_subset_erase _ (subset_insert _ _)
    have hbF₁ : s(a, b) ∈ F₁ := mem_erase.2 ⟨fun he => hbF (he ▸ hfF), mem_insert_self _ _⟩
    have hq₁ := mem_edgeSet_of_erase_subset hsub hqa
    have hab₁ : (fromEdgeSet (F₁ : Set (Sym2 V))).Reachable a b' :=
      .trans ((fromEdgeSet_adj _).2 ⟨hbF₁, hab.ne⟩).reachable
        (r.transfer _ (mem_edgeSet_of_erase_subset hsub hra)).reachable
    have hT₁ : insert s(a', b') F₁ ∈ G.spanningTrees := insert_mem_spanningTrees
      (mem_rootedForests_pair_of_reachable_of_reachable hF₁F haa₁.ne
        (q.transfer _ hq₁).reachable.symm hab₁.symm) hab'
    have h₁ := ih hF₁F haa₁ (q.transfer _ hq₁) (hq.transfer _) hab₁ x a
      (by simpa using hn)
    rw [hF₁, insert_erase (mem_insert_of_mem hfF), ← hF₁] at h₁
    -- In the resulting tree, exchange `s(a, b)` for `s(a₁, a)`.
    have hsub' : F.erase s(a₁, a) ⊆ insert s(a', b') (F.erase s(a₁, a)) := subset_insert _ _
    refine h₁.trans (reflTransGen_rootMove_restore hfF hbF hne haa₁ hT₁ ?_ a y)
    refine (q.transfer _ (mem_edgeSet_of_erase_subset hsub' hqa)).reachable.trans (.trans ?_
      (r.transfer _ (mem_edgeSet_of_erase_subset hsub' hra)).reachable.symm)
    exact ((fromEdgeSet_adj _).2 ⟨mem_insert_self _ _, hab'.ne⟩).reachable

/-- **Moving the root connects all rooted spanning trees.** For any two spanning trees `T`, `T'` of
`G` and any two vertices `r`, `r'`, moves of the root along edges of `G`, each from a rooted tree
`(x, S)` to `(y, treeStep S x y)` with `x` and `y` adjacent in `G`, lead from `(r, T)` to
`(r', T')`. -/
theorem reflTransGen_treeStep {T T' : Finset (Sym2 V)} (hT : T ∈ G.spanningTrees)
    (hT' : T' ∈ G.spanningTrees) (r r' : V) :
    ReflTransGen (fun p q : V × Finset (Sym2 V) => G.Adj p.1 q.1 ∧ q.2 = treeStep p.2 p.1 q.1)
      (r, T) (r', T') := by
  induction hn : #(T' \ T) using Nat.strong_induction_on generalizing T' r' with
  | _ n ih =>
  by_cases hsub : T' ⊆ T
  · -- Spanning trees have the same number of edges.
    have := finite_of_mem_spanningTrees hT
    have := Fintype.ofFinite V
    have h₁ := card_add_one_of_mem_spanningTrees hT
    have h₂ := card_add_one_of_mem_spanningTrees hT'
    rw [eq_of_subset_of_card_le hsub (by omega)]
    exact reflTransGen_rootMove_same hT r r'
  -- Exchange an edge `s(a, b)` of `T'` outside `T` for an edge `s(c, d)` of `T`.
  obtain ⟨e, he, heT⟩ := not_subset.1 hsub
  induction e using Sym2.ind with | _ a b =>
  have hab := adj_of_mk_mem_spanningTrees hT' he
  have hF := erase_mem_rootedForests_pair hT' he
  set F := T'.erase s(a, b) with hFdef
  have hsep := reachable_iff_not_reachable_of_mem_rootedForests_pair hF hab.ne
  obtain ⟨p⟩ := (mem_spanningTrees.1 hT).2.connected.preconnected a b
  obtain ⟨⟨⟨c, d⟩, hcd⟩, -, hc, hd⟩ := p.exists_boundary_dart
    {v | (fromEdgeSet (F : Set (Sym2 V))).Reachable v a} .rfl fun h => (hsep b).1 h .rfl
  replace hd := not_not.1 (mt (hsep d).2 hd)
  have hcdT : s(c, d) ∈ T := ((fromEdgeSet_adj _).1 hcd).1
  have hcdG := adj_of_mk_mem_spanningTrees hT hcdT
  have hF' := mem_rootedForests_pair_of_reachable_of_reachable hF hab.ne hc hd
  obtain ⟨q, hq⟩ := hc.some.toPath
  have h := reflTransGen_rootMove_of_isPath hF' hcdG q hq hd hab r r'
  rw [hFdef, insert_erase he, ← hFdef] at h
  refine (ih _ ?_ (insert_mem_spanningTrees hF' hcdG) r rfl).trans h
  rw [← hn, insert_sdiff_of_mem _ hcdT]
  exact card_lt_card <| (sdiff_subset_sdiff (erase_subset _ _) le_rfl).ssubset_of_mem_notMem
    (mem_sdiff.2 ⟨he, heT⟩) (by simp)

end SimpleGraph
