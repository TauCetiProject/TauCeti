/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Data.List.Chain
import TauCeti.Data.List.Rotate

/-!
# The Chvátal-Erdős theorem

A graph on at least three vertices whose independence number is at most its vertex connectivity
is Hamiltonian.

The proof follows the proof of Diestel, Proposition 10.1.2. A cycle is written as a closed list
`L`: a list without duplicates such that `L ++ L` is a chain of adjacent vertices. The successor
of an entry `a` of `L` on the cycle is `L.formPerm a`. Take a longest closed list `L`, and suppose
that a vertex `v` is not on it. Let `D` be the set of vertices that `v` reaches by a walk that
avoids `L`, and let `N` be the set of entries of `L` with a neighbour in `D`.

* The successor of an entry of `N` is not in `N`, and the successors of two distinct entries of
  `N` are not adjacent: otherwise a walk through `D` makes the closed list longer.
* The set `N` separates `v` from the entries of `L` outside `N`, so it has at least as many
  elements as the vertex connectivity, which is at least the independence number.
* The successors of the entries of `N`, together with `v`, form an independent set with one more
  element than `N`. This is a contradiction.

So a longest closed list contains each vertex, and it gives a Hamilton cycle. An edge is a closed
list of length two, so the argument needs no separate proof that a cycle exists.

The hypothesis `3 ≤ Fintype.card V` is necessary: the graph on two adjacent vertices has
independence number `1` and vertex connectivity `1`, but it is not Hamiltonian.

## Main statements

* `SimpleGraph.isHamiltonian_of_indepNum_le_vertexConnectivity`: the Chvátal-Erdős theorem.

## References

* Chvátal and Erdős, 1972.
* Diestel, *Graph Theory*, Proposition 10.1.2, p. 325.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
/-- A chain `Q` with the entries of a longest closed list `L`, closed up through a walk `p0` that
avoids `L`, gives a longer closed list. So no such chain and walk exist. -/
private theorem false_of_perm {L Q : List V} {d d' : V} (hL : L.Nodup)
    (hmax : ∀ L' : List V, (L' ++ L').IsChain G.Adj → L'.Nodup → L'.length ≤ L.length)
    (hQ : Q.Perm L) (hQc : Q.IsChain G.Adj) (hQ0 : Q ≠ []) (p0 : G.Walk d d')
    (hpL : ∀ x ∈ p0.support, x ∉ L) (hd : ∀ x ∈ Q.getLast?, G.Adj x d)
    (hd' : ∀ y ∈ Q.head?, G.Adj d' y) : False := by
  classical
  -- The new closed list is `Q` followed by the vertices of a path `p` from `d` to `d'`.
  obtain ⟨p, hp, hpL⟩ : ∃ p : G.Walk d d', p.IsPath ∧ ∀ x ∈ p.support, x ∉ L :=
    ⟨p0.bypass, p0.bypass_isPath, fun x hx ↦ hpL x (p0.support_bypass_subset_support hx)⟩
  have hhead : p.support.head? = some d := by cases p <;> simp
  have hlast : p.support.getLast? = some d' := by
    rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
  have h₁ : (Q ++ p.support).IsChain G.Adj :=
    hQc.append p.isChain_adj_support (by simpa [hhead] using hd)
  have h₂ : (p.support ++ Q).IsChain G.Adj :=
    p.isChain_adj_support.append hQc (by simpa [hlast] using hd')
  have hc := List.IsChain.append_self_of_overlap (l₂ := []) (l₄ := [])
    (by simpa using h₁) (by simpa using h₂) hQ0 p.support_ne_nil
  have hn : (Q ++ p.support).Nodup := List.nodup_append.2 ⟨hQ.nodup_iff.2 hL, hp.support_nodup,
    by
    rintro x hx _ hy rfl
    exact hpL x hy (hQ.subset hx)⟩
  have hle := hmax _ (by simpa using hc) hn
  rw [List.length_append, hQ.length_eq] at hle
  exact (List.length_pos_of_ne_nil p.support_ne_nil).ne' (by omega)

omit [Fintype V] in
/-- **First crossover.** If an entry `a` of a longest closed list `L` and its successor are joined
by a walk `p` through vertices outside `L`, then `L` is not longest. -/
private theorem false_of_adj_formPerm {L : List V} (hLc : (L ++ L).IsChain G.Adj) (hL : L.Nodup)
    (hmax : ∀ L' : List V, (L' ++ L').IsChain G.Adj → L'.Nodup → L'.length ≤ L.length)
    {a d d' : V} (ha : a ∈ L) (p : G.Walk d d') (hpL : ∀ x ∈ p.support, x ∉ L)
    (had : G.Adj a d) (hd' : G.Adj d' (L.formPerm a)) : False := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  -- Rotate `L` so that it ends with `a`; then the successor of `a` is the head of the rotation.
  have hrot : (t ++ s ++ [a]) ~r (s ++ a :: t) := by
    simpa using List.isRotated_append (l := t) (l' := s ++ [a])
  rw [← List.formPerm_eq_of_isRotated (hrot.nodup_iff.2 hL) hrot] at hd'
  refine false_of_perm hL hmax hrot.perm
    (hrot.isChain_append_self_iff.2 hLc).left_of_append (by simp) p hpL (by simpa using had) ?_
  generalize t ++ s = l at hd' ⊢
  cases l <;> simpa using hd'

omit [Fintype V] in
/-- **Second crossover.** If an entry `a` of a longest closed list `L` and a vertex `b` are
joined by a walk `p` through vertices outside `L`, then the successors of `a` and `b` are not
adjacent. -/
private theorem false_of_adj_formPerm_formPerm {L : List V} (hLc : (L ++ L).IsChain G.Adj)
    (hL : L.Nodup)
    (hmax : ∀ L' : List V, (L' ++ L').IsChain G.Adj → L'.Nodup → L'.length ≤ L.length)
    {a b d d' : V} (ha : a ∈ L) (p : G.Walk d d')
    (hpL : ∀ x ∈ p.support, x ∉ L) (had : G.Adj a d) (hd' : G.Adj d' b)
    (hadj : G.Adj (L.formPerm a) (L.formPerm b)) : False := by
  obtain rfl | hab := eq_or_ne a b
  · exact hadj.ne rfl
  -- If `b` is not on `L`, then it is its own successor, and the first crossover applies.
  by_cases hb : b ∉ L
  · rw [List.formPerm_apply_of_notMem hb] at hadj
    refine false_of_adj_formPerm hLc hL hmax ha (p.concat hd') (fun x hx ↦ ?_) had hadj.symm
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    exacts [hpL x hx, hb]
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  have hbts : b ∈ t ++ s := by
    simp only [List.mem_append, List.mem_cons, not_or, not_and, not_not] at hb ⊢
    tauto
  obtain ⟨s', t', hst⟩ := List.append_of_mem hbts
  -- Write the rotation of `L` that ends with `a` as `X ++ Y`, where `X = s' ++ [b]` ends with `b`.
  have hrot : (s' ++ [b] ++ (t' ++ [a])) ~r (s ++ a :: t) := by
    have h := List.isRotated_append (l := t) (l' := s ++ [a])
    rw [← List.append_assoc t, hst] at h
    simpa using h
  have hrot' : (t' ++ [a] ++ s' ++ [b]) ~r (s' ++ [b] ++ (t' ++ [a])) := by
    simpa using List.isRotated_append (l := t' ++ [a]) (l' := s' ++ [b])
  replace hadj : G.Adj ((s' ++ [b] ++ (t' ++ [a])).formPerm a)
      ((t' ++ [a] ++ s' ++ [b]).formPerm b) := by
    rwa [List.formPerm_eq_of_isRotated (hrot.nodup_iff.2 hL) hrot,
      List.formPerm_eq_of_isRotated ((hrot'.trans hrot).nodup_iff.2 hL) (hrot'.trans hrot)]
  rw [show s' ++ [b] ++ (t' ++ [a]) = s' ++ b :: t' ++ [a] by simp,
    List.formPerm_concat_apply_last, show t' ++ [a] ++ s' ++ [b] = t' ++ a :: s' ++ [b] by simp,
    List.formPerm_concat_apply_last] at hadj
  have hc := (hrot.isChain_append_self_iff.2 hLc).left_of_append
  -- The new cycle runs backward along `X`, crosses to `Y`, runs along `Y` to `a`, and returns
  -- through `p` to `b`.
  refine false_of_perm (Q := (s' ++ [b]).reverse ++ (t' ++ [a])) hL hmax
    (((List.reverse_perm _).append_right _).trans hrot.perm)
    ((List.isChain_reverse.2 (hc.left_of_append.imp fun _ _ h ↦ h.symm)).append
      hc.right_of_append ?_) (by simp) p hpL (by rw [List.getLast?_append]; simpa using had)
    (by simpa using hd')
  rw [List.getLast?_reverse]
  rcases s' with _ | ⟨x, s'⟩ <;> rcases t' with _ | ⟨y, t'⟩ <;> simpa using hadj

omit [Fintype V] in
/-- If the successors of the entries of a set `N` of entries of a list `L` are pairwise
nonadjacent, and a vertex `v` outside `L` is adjacent to none of them, then these successors and
`v` form an independent set of `#N + 1` vertices. -/
private theorem card_add_one_le_indepNum [Finite V] {L : List V} {N : Finset V} {v : V}
    (hv : v ∉ L) (hNL : ∀ a ∈ N, a ∈ L) (hvN : ∀ a ∈ N, ¬G.Adj v (L.formPerm a))
    (hNN : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → ¬G.Adj (L.formPerm a) (L.formPerm b)) :
    #N + 1 ≤ G.indepNum := by
  have hind : G.IsIndepSet (insert v (N.image L.formPerm) : Finset V) := by
    rw [isIndepSet_iff, coe_insert, Set.pairwise_insert, coe_image]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, haN, rfl⟩ _ ⟨b, hbN, rfl⟩ hne
      exact hNN a haN b hbN fun h ↦ hne (congrArg _ h)
    · rintro _ ⟨a, haN, rfl⟩ -
      exact ⟨hvN a haN, fun h ↦ hvN a haN h.symm⟩
  have hcard := hind.card_le_indepNum
  rwa [card_insert_of_notMem fun h ↦ ?_, card_image_of_injective _ (Equiv.injective _)] at hcard
  obtain ⟨a, haN, rfl⟩ := mem_image.1 h
  exact hv (List.formPerm_apply_mem_of_mem (hNL a haN))

omit [Fintype V] [DecidableEq V] in
/-- A longest closed list in a graph whose vertex connectivity is at least its independence number
contains each vertex. -/
private theorem mem_of_forall_length_le [Finite V] (hk : G.IsVertexConnected G.indepNum)
    {L : List V} (hLc : (L ++ L).IsChain G.Adj) (hL : L.Nodup) (hL0 : L ≠ [])
    (hmax : ∀ L' : List V, (L' ++ L').IsChain G.Adj → L'.Nodup → L'.length ≤ L.length)
    (v : V) : v ∈ L := by
  classical
  by_contra hv
  -- `D` is the set of vertices that `v` reaches by a walk that avoids `L`.
  let D : Set V := {w | ∃ p : G.Walk v w, ∀ x ∈ p.support, x ∉ L}
  have hDL : ∀ d ∈ D, d ∉ L := fun d ⟨p, hp⟩ ↦ hp d p.end_mem_support
  have hpath : ∀ d ∈ D, ∀ d' ∈ D, ∃ p : G.Walk d d', ∀ x ∈ p.support, x ∉ L := by
    rintro d ⟨p, hp⟩ d' ⟨p', hp'⟩
    refine ⟨p.reverse.append p', fun x hx ↦ ?_⟩
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hx
    exact hx.elim (hp x) (hp' x)
  -- `N` is the set of entries of `L` with a neighbour in `D`.
  let N : Finset V := {c ∈ L.toFinset | ∃ d ∈ D, G.Adj c d}
  have hN : ∀ c, c ∈ N ↔ c ∈ L ∧ ∃ d ∈ D, G.Adj c d := fun c ↦ by simp [N]
  have hA : ∀ a ∈ N, L.formPerm a ∉ N := by
    intro a haN hsN
    obtain ⟨ha, d, hd, had⟩ := (hN a).1 haN
    obtain ⟨-, d', hd', hd'a⟩ := (hN _).1 hsN
    obtain ⟨p, hpL⟩ := hpath d hd d' hd'
    exact false_of_adj_formPerm hLc hL hmax ha p hpL had hd'a.symm
  have hvD : v ∈ D := ⟨.nil, by simpa using hv⟩
  have hsep : G.indepNum ≤ #N := by
    by_contra! hlt
    -- An entry `c` of `L` outside `N`: the head of `L`, or its successor.
    obtain ⟨c, hcL, hcN⟩ : ∃ c ∈ L, c ∉ N := by
      by_cases h : L.head hL0 ∈ N
      · exact ⟨_, List.formPerm_apply_mem_of_mem (L.head_mem hL0), hA _ h⟩
      · exact ⟨_, L.head_mem hL0, h⟩
    obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.1 (hk.isVertexReachable v c)
      (s := (N : Set V)) (by exact_mod_cast hlt) (fun h ↦ hv ((hN v).1 h).1) hcN
    obtain ⟨e, he, heD, heD'⟩ := p.exists_boundary_dart D hvD fun h ↦ hDL c h hcL
    -- The edge `e` leaves `D`, so it ends on `L`, hence in `N`.
    have heL : e.snd ∈ L := by
      by_contra h
      obtain ⟨q, hq⟩ := heD
      refine heD' ⟨q.concat e.adj, fun x hx ↦ ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      exacts [hq x hx, h]
    exact hp _ (p.dart_snd_mem_support_of_mem_darts he) ((hN _).2 ⟨heL, _, heD, e.adj.symm⟩)
  refine (card_add_one_le_indepNum hv (fun a haN ↦ ((hN a).1 haN).1) ?_ ?_).not_gt
    (Nat.lt_succ_of_le hsep)
  · intro a haN hadj
    exact hA a haN ((hN _).2 ⟨List.formPerm_apply_mem_of_mem ((hN a).1 haN).1, v, hvD, hadj.symm⟩)
  · rintro a haN b hbN - hadj
    obtain ⟨ha, d, hd, had⟩ := (hN a).1 haN
    obtain ⟨-, d', hd', hbd'⟩ := (hN b).1 hbN
    obtain ⟨p, hpL⟩ := hpath d hd d' hd'
    exact false_of_adj_formPerm_formPerm hLc hL hmax ha p hpL had hbd'.symm hadj

/-- **The Chvátal-Erdős theorem.** A graph on at least three vertices whose independence number
is at most its vertex connectivity is Hamiltonian. The hypothesis `3 ≤ Fintype.card V` is
necessary: the graph on two adjacent vertices satisfies the other hypothesis. -/
theorem isHamiltonian_of_indepNum_le_vertexConnectivity (hn : 3 ≤ Fintype.card V)
    (h : (G.indepNum : ℕ∞) ≤ G.vertexConnectivity) : G.IsHamiltonian := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hk := (isVertexConnected_iff_le_vertexConnectivity _).2 h
  -- The independence number is positive, so the graph is connected, so it has an edge.
  have hα : G.indepNum ≠ 0 := G.indepNum_pos.ne'
  obtain ⟨x, y, hxy⟩ : ∃ x y, G.Adj x y :=
    ⟨_, (hk.preconnected (by exact_mod_cast hα)).exists_adj_of_nontrivial (Classical.arbitrary V)⟩
  -- A longest closed list.
  classical
  let P : ℕ → Prop := fun m ↦ ∃ L : List V, (L ++ L).IsChain G.Adj ∧ L.Nodup ∧ L.length = m
  have hP2 : P 2 := ⟨[x, y], by simp [hxy, hxy.symm], by simp [hxy.ne], rfl⟩
  have hPle : ∀ m, P m → m ≤ Fintype.card V := by
    rintro _ ⟨L, -, hL, rfl⟩
    exact hL.length_le_card
  obtain ⟨L, hLc, hL, hm⟩ := Nat.findGreatest_spec (hPle 2 hP2) hP2
  have hmax : ∀ L' : List V, (L' ++ L').IsChain G.Adj → L'.Nodup → L'.length ≤ L.length :=
    fun L' h₁ h₂ ↦ by
      rw [hm]
      exact Nat.le_findGreatest (hPle _ ⟨L', h₁, h₂, rfl⟩) ⟨L', h₁, h₂, rfl⟩
  have hL0 : L ≠ [] := by
    rintro rfl
    have := Nat.le_findGreatest (hPle 2 hP2) hP2
    rw [List.length_nil] at hm
    omega
  -- The longest closed list contains each vertex, so it gives a Hamilton cycle.
  have hp : (Walk.ofSupport L hL0 hLc.left_of_append).IsHamiltonian :=
    (Walk.IsPath.mk' (by simpa using hL)).isHamiltonian_iff.2
      (by simpa using mem_of_forall_length_le hk hLc hL hL0 hmax)
  exact hp.isHamiltonian_of_adj (hLc.rel_getLast_head_of_append hL0 hL0).symm
    (by rw [hp.length_eq]; omega)

end SimpleGraph
