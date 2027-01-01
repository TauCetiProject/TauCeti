/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Basic
public import TauCeti.Combinatorics.SimpleGraph.Walk.InducedPath

import TauCeti.Combinatorics.SimpleGraph.Clique.CliqueCoclique
import TauCeti.Combinatorics.SimpleGraph.Coloring.IndepNum
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Subgraph
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Berge graphs

A graph is Berge if neither it nor its complement contains an induced odd cycle of length at
least five. The forbidden cycles can equivalently be tested on walks: every hole in the graph
and in its complement must have even length. This allows parity arguments about specific walks
to use the forbidden-induced-subgraph definition directly. In particular, two induced paths that
close up into a hole have lengths of the same parity, a vertex adjacent to both ends of an odd
induced path of length at least three has a neighbour in its interior, and an induced path has odd
length if its ends are the only neighbours on it of two adjacent vertices, one for each end.

The vertex type may be infinite. Every obstruction is witnessed on the finite image of an
embedded cycle graph.

Odd antiholes are imperfect (`TauCeti.not_isPerfect_compl_cycleGraph_of_odd`). Since odd holes
are imperfect too, every perfect graph is Berge (`SimpleGraph.IsPerfect.isBerge`). In particular
every bipartite graph is Berge.

## References

* M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*,
  Annals of Mathematics 164 (2006), 51–229.
* M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *Progress on perfect graphs*,
  Mathematical Programming 97 (2003), 405–422, §1, for odd antihole imperfection.
-/

public section

namespace TauCeti

open SimpleGraph

/-- The complement of an odd cycle graph on at least five vertices is imperfect. -/
theorem not_isPerfect_compl_cycleGraph_of_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    ¬(cycleGraph n)ᶜ.IsPerfect := by
  intro h
  have hle := indepNum_mul_cliqueNum_le_of_isPretransitive
    (isVertexTransitive_iff_isPretransitive.1 (isVertexTransitive_cycleGraph n))
  rw [Fintype.card_fin] at hle
  -- Perfection of the complement forces the reverse bound by counting its colour classes.
  have hge := h.colorable_cliqueNum.card_le_mul_indepNum
  rw [Fintype.card_fin, cliqueNum_compl, indepNum_compl] at hge
  have hcard := le_antisymm hge hle
  rw [cliqueNum_cycleGraph, ite_eq_right (by omega)] at hcard
  apply Nat.not_even_iff_odd.mpr hodd
  rw [hcard, Nat.mul_comm]
  exact even_two_mul _

end TauCeti

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph is *Berge* if it and its complement contain no induced odd cycle of length at least
five. -/
def IsBerge (G : SimpleGraph V) : Prop :=
  ∀ n, 5 ≤ n → Odd n → ¬cycleGraph n ⊴ G ∧ ¬cycleGraph n ⊴ Gᶜ

theorem isBerge_def :
    G.IsBerge ↔ ∀ n, 5 ≤ n → Odd n → ¬cycleGraph n ⊴ G ∧ ¬cycleGraph n ⊴ Gᶜ :=
  Iff.rfl

/-- Taking the complement preserves the Berge property. -/
theorem IsBerge.compl (hG : G.IsBerge) : Gᶜ.IsBerge := by
  intro n hn ho
  simpa only [compl_compl] using (hG n hn ho).symm

@[simp]
theorem isBerge_compl_iff : Gᶜ.IsBerge ↔ G.IsBerge :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsBerge.compl⟩

/-- Induced containment preserves the Berge property downwards. -/
theorem IsBerge.of_isIndContained (hG : G.IsBerge) (h : H ⊴ G) : H.IsBerge := by
  intro n hn ho
  obtain ⟨hg, hc⟩ := hG n hn ho
  exact ⟨fun e ↦ hg (e.trans h), fun e ↦ hc (e.trans h.compl)⟩

/-- Every induced subgraph of a Berge graph is Berge. -/
theorem IsBerge.induce (hG : G.IsBerge) (s : Set V) : (G.induce s).IsBerge :=
  hG.of_isIndContained (Embedding.induce s).isIndContained

/-- Being Berge is invariant under graph isomorphisms. -/
theorem Iso.isBerge_iff (e : G ≃g H) : G.IsBerge ↔ H.IsBerge :=
  ⟨fun h ↦ h.of_isIndContained e.isIndContained', fun h ↦ h.of_isIndContained e.isIndContained⟩

/-- An odd cycle graph on at least five vertices is itself a forbidden induced subgraph. -/
theorem not_isBerge_cycleGraph {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) : ¬(cycleGraph n).IsBerge :=
  fun h ↦ (h n hn ho).1 .rfl

/-- Every perfect graph is Berge, the forward implication of the strong perfect graph theorem. -/
theorem IsPerfect.isBerge (hG : G.IsPerfect) : G.IsBerge := by
  refine isBerge_def.2 fun n hn ho ↦ ⟨?_, ?_⟩
  · exact fun h ↦ not_isPerfect_cycleGraph_of_odd hn ho (hG.of_isIndContained h)
  · intro h
    have h' : (cycleGraph n)ᶜ ⊴ G := by simpa only [compl_compl] using h.compl
    exact TauCeti.not_isPerfect_compl_cycleGraph_of_odd hn ho (hG.of_isIndContained h')

/-- Every bipartite graph is Berge. -/
theorem IsBipartite.isBerge (hG : G.IsBipartite) : G.IsBerge :=
  hG.isPerfect.isBerge

/-- A graph is Berge exactly when all its finite induced subgraphs are Berge. -/
theorem isBerge_iff_forall_finite_induce :
    G.IsBerge ↔ ∀ s : Set V, s.Finite → (G.induce s).IsBerge := by
  refine ⟨fun h s _ ↦ h.induce s, fun h ↦ ?_⟩
  have transfer {U : Type} [Finite U] {F : SimpleGraph U} (e : F ⊴ G) : F.IsBerge := by
    obtain ⟨f⟩ := e
    exact f.isoInduceRange.isBerge_iff.2 (h _ (Set.finite_range f))
  intro n hn ho
  have hcycle := not_isBerge_cycleGraph hn ho
  refine ⟨fun e ↦ hcycle (transfer e), fun e ↦ ?_⟩
  have he : (cycleGraph n)ᶜ ⊴ G := by simpa only [compl_compl] using e.compl
  exact hcycle (isBerge_compl_iff.1 (transfer he))

/-- In a Berge graph every hole has even length. -/
theorem IsBerge.even_length_of_isHole (hG : G.IsBerge) {v : V} {c : G.Walk v v}
    (hc : c.IsHole) : Even c.length := by
  by_contra! ho
  have hfive : 5 ≤ c.length := by have := hc.four_le_length; obtain ⟨k, hk⟩ := ho; omega
  exact (hG _ hfive ho).1 hc.cycleGraph_isIndContained

/-- **Parity of paths in a Berge graph.** Two internally disjoint induced paths between distinct
nonadjacent vertices, with no edge between the two interiors, have lengths of the same parity. -/
theorem IsBerge.even_length_iff_of_isInducedPath (hG : G.IsBerge) {u v : V} {p q : G.Walk u v}
    (hp : p.IsInducedPath) (hq : q.IsInducedPath) (huv : u ≠ v) (hadj : ¬G.Adj u v)
    (hd : p.InternallyDisjoint q)
    (hpq : ∀ y ∈ p.interior, ∀ z ∈ q.interior, ¬G.Adj y z) :
    Even p.length ↔ Even q.length := by
  have := hG.even_length_of_isHole (hp.isHole_append_reverse hq huv hadj hd hpq)
  rw [Walk.length_append, Walk.length_reverse] at this
  exact Nat.even_add.1 this

/-- In a Berge graph, a vertex adjacent to both ends of an induced path of odd length
at least three is adjacent to some interior vertex of it. -/
theorem IsBerge.exists_mem_interior_adj (hG : G.IsBerge) {u v x : V} {p : G.Walk u v}
    (hp : p.IsInducedPath) (hodd : Odd p.length) (hl : 3 ≤ p.length)
    (hux : G.Adj u x) (hvx : G.Adj v x) : ∃ y ∈ p.interior, G.Adj y x := by
  have hx : x ∉ p.support := fun h ↦ by
    have := hp.length_eq_two_of_mem_support h hux hvx
    omega
  by_contra! hn
  have := hG.even_length_of_isHole (hp.isHole_concat_concat (by lia) hx hux hvx hn)
  rw [Walk.length_concat, Walk.length_concat] at this
  exact Nat.not_even_iff_odd.2 hodd (by simpa [Nat.even_add_one] using this)

/-- In a Berge graph, let two adjacent vertices `x` and `y` each have exactly one neighbour on an
induced path with distinct ends, namely its last vertex for `x` and its first vertex for `y`. Then
the path has odd length. -/
theorem IsBerge.odd_length_of_adj (hG : G.IsBerge) {u v x y : V} {p : G.Walk u v}
    (hp : p.IsInducedPath) (huv : u ≠ v) (hxy : G.Adj x y)
    (hx : ∀ w ∈ p.support, G.Adj w x ↔ w = v) (hy : ∀ w ∈ p.support, G.Adj w y ↔ w = u) :
    Odd p.length := by
  have hvx := (hx v p.end_mem_support).mpr rfl
  have huy := (hy u p.start_mem_support).mpr rfl
  -- a vertex of the path with only one neighbour on it is an end, so the path is a single edge
  have single {s t z : V} {q : G.Walk s t} (hq : q.IsInducedPath) (hz : z ∈ q.support)
      (htz : G.Adj t z) (h : ∀ w ∈ q.support, G.Adj w z → w = t) : q.length = 1 := by
    by_cases hzs : z = s
    · exact hq.adj_iff_length_eq_one.mp (hzs ▸ htz.symm)
    · obtain ⟨w, hw, hne⟩ := hq.isPath.exists_toSubgraph_adj_ne hz hzs htz.ne.symm t
      exact (hne (h w (Walk.mem_support_of_adj_toSubgraph hw.symm) hw.symm.adj_sub)).elim
  by_cases hxp : x ∈ p.support
  · simp [single hp hxp hvx fun w hw ↦ (hx w hw).mp]
  by_cases hyp : y ∈ p.support
  · have := single hp.reverse (by simpa using hyp) huy fun w hw ↦ (hy w (by simpa using hw)).mp
    rw [Walk.length_reverse] at this
    simp [this]
  have := hG.even_length_of_isHole (hp.isHole_concat_concat_concat
    (Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv)) hvx hxy huy.symm hxp hyp
    (fun w hw ↦ (hx w hw).mp) fun w hw ↦ (hy w hw).mp)
  simpa [Nat.even_add_one] using this

/-- In a Berge graph, if two nonadjacent vertices see only opposite ends of an odd induced
path, every common neighbour lies outside the path and sees a vertex of it. -/
theorem IsBerge.exists_mem_support_adj_of_odd_interval (hG : G.IsBerge)
    {s t a b : V} {q : G.Walk s t} (hq : q.IsInducedPath)
    (ho : Odd q.length) (hab : Gᶜ.Adj a b)
    (hsa : G.Adj s a) (htb : G.Adj t b)
    (hna : ∀ w ∈ q.support, G.Adj w a → w = s)
    (hnb : ∀ w ∈ q.support, G.Adj w b → w = t)
    {z : V} (hza : G.Adj z a) (hzb : G.Adj z b) :
    z ∉ q.support ∧ ∃ w ∈ q.support, G.Adj w z := by
  have hst := hq.isPath.nil_iff_eq.not.mp (Walk.not_nil_iff_lt_length.mpr ho.pos)
  have hz : z ∉ q.support := fun h ↦ hst ((hna z h hza).symm.trans (hnb z h hzb))
  have exclude {u v x : V} {p : G.Walk u v} (hp : p.IsPath) (hxu : x ≠ u) (hx : x ≠ v)
      (h : ∀ w ∈ p.support, G.Adj w x → w = u) : x ∉ p.support := by
    intro hm
    obtain ⟨w, hw, hne⟩ := hp.exists_toSubgraph_adj_ne hm hxu hx u
    exact hne (h w (Walk.mem_support_of_adj_toSubgraph hw.symm) hw.symm.adj_sub)
  have ha := exclude hq.isPath hsa.ne.symm
    (fun e ↦ ((G.compl_adj _ _).mp hab).2 (e.symm ▸ htb)) hna
  have hb := exclude hq.reverse.isPath htb.ne.symm
    (fun e ↦ ((G.compl_adj _ _).mp hab).2 (e.symm ▸ hsa.symm)) (by simpa using hnb)
  rw [Walk.support_reverse, List.mem_reverse] at hb
  have hpath := hq.cons_concat hsa.symm htb hab ha hb hna hnb
  obtain ⟨w, hw, hadj⟩ := hG.exists_mem_interior_adj hpath
    (by simpa [Nat.odd_add_one] using ho)
    (by have := ho.pos; simp only [Walk.length_concat, Walk.length_cons]; omega)
    hza.symm hzb.symm
  rw [Walk.interior_cons_concat _ _ ha hb] at hw
  exact ⟨hz, w, hw, hadj⟩

/-- In a Berge graph, a vertex adjacent to every interior vertex of an odd antipath of
length at least three is adjacent to at least one end. -/
theorem IsBerge.adj_or_adj_of_odd_antipath (hG : G.IsBerge) {a b x : V}
    {r : Gᶜ.Walk a b} (hr : r.IsInducedPath)
    (ho : Odd r.length) (h₁ : r.length ≠ 1)
    (hx : ∀ w ∈ r.interior, G.Adj x w) : G.Adj a x ∨ G.Adj b x := by
  by_contra! hn
  have hab : G.Adj a b := by
    by_contra h
    have hne := hr.isPath.nil_iff_eq.not.mp (Walk.not_nil_iff_lt_length.mpr ho.pos)
    exact h₁ (hr.adj_iff_length_eq_one.mp ((G.compl_adj _ _).mpr ⟨hne, h⟩))
  obtain ⟨w, hw, h⟩ := hG.compl.exists_mem_interior_adj hr ho
    (by have := Nat.odd_iff.mp ho; omega)
    ((G.compl_adj _ _).mpr ⟨fun (e : a = x) ↦ hn.2 (e ▸ hab.symm), hn.1⟩)
    ((G.compl_adj _ _).mpr ⟨fun (e : b = x) ↦ hn.1 (e ▸ hab), hn.2⟩)
  exact ((G.compl_adj _ _).mp h).2 (hx w hw).symm

/-- In a Berge graph, two vertices each adjacent to every vertex of an even antipath
of length at least two except its corresponding end must be adjacent to each other. -/
theorem IsBerge.adj_of_even_antipath (hG : G.IsBerge) {a b x y : V}
    {q : Gᶜ.Walk a b} (hq : q.IsInducedPath) (hl : 2 ≤ q.length) (he : Even q.length)
    (hx : ∀ w ∈ q.support, G.Adj x w ↔ w ≠ a)
    (hy : ∀ w ∈ q.support, G.Adj y w ↔ w ≠ b) : G.Adj x y := by
  by_contra hxy
  obtain ⟨_, _, _, hc⟩ := hq.exists_isHole_compl_of_adj_iff_ne
    (Walk.not_nil_iff_lt_length.mpr (by omega)) hxy hx hy
  exact Nat.not_odd_iff_even.mpr he (by
    simpa [Nat.even_add_one, Nat.odd_add_one] using hG.compl.even_length_of_isHole hc)

/-- In a Berge graph, an induced antipath between the second and penultimate vertices of
an induced path of length at least three has odd length if both ends of the path see every
interior vertex of the antipath. -/
theorem IsBerge.odd_length_antipath_of_three_le_length (hG : G.IsBerge) {u v : V}
    {p : G.Walk u v} (hp : p.IsInducedPath) (hl : 3 ≤ p.length)
    {r : Gᶜ.Walk p.snd p.penultimate} (hr : r.IsInducedPath)
    (hu : ∀ w ∈ r.interior, G.Adj u w) (hv : ∀ w ∈ r.interior, G.Adj v w) :
    Odd r.length := by
  have hnil : ¬p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hus := p.adj_snd hnil
  have htv := p.adj_penultimate hnil
  have huv : ¬G.Adj u v := fun h ↦ by
    have := hp.adj_iff_length_eq_one.mp h
    omega
  have hst : p.snd ≠ p.penultimate := fun h ↦ by
    have := hp.isPath.getVert_injOn (by simp; omega) (by simp) h
    omega
  have hsv : ¬G.Adj p.snd v := by
    have hn := (hp.adj_getVert_iff_succ (i := 1) (by omega) le_rfl).not.mpr (by omega)
    simpa [Walk.snd] using hn
  have hut : ¬G.Adj u p.penultimate := by
    have hn := (hp.adj_getVert_iff_succ (i := 0) (j := p.length - 1)
      (by omega) (by omega)).not.mpr (by omega)
    simpa [Walk.penultimate] using hn
  have hx : ∀ w ∈ r.support, G.Adj v w ↔ w ≠ p.snd := by
    intro w hw
    rcases Walk.mem_support_iff_eq_or_mem_interior.mp hw with rfl | rfl | hw
    · simp [show ¬G.Adj v p.snd from fun h ↦ hsv h.symm]
    · simp [htv.symm, hst.symm]
    · simp [hv w hw, (Walk.mem_interior.mp hw).2.1]
  have hy : ∀ w ∈ r.support, G.Adj u w ↔ w ≠ p.penultimate := by
    intro w hw
    rcases Walk.mem_support_iff_eq_or_mem_interior.mp hw with rfl | rfl | hw
    · simp [hus, hst]
    · simp [hut]
    · simp [hu w hw, (Walk.mem_interior.mp hw).2.2]
  obtain ⟨_, _, _, hc⟩ := hr.exists_isHole_compl_of_adj_iff_ne
    (hr.isPath.nil_iff_eq.not.mpr hst) (fun h ↦ huv h.symm) hx hy
  simpa [Nat.even_add_one, Nat.odd_add_one] using hG.compl.even_length_of_isHole hc

/-- A graph is Berge exactly when every hole in it and in its complement has even length. -/
theorem isBerge_iff_forall_isHole :
    G.IsBerge ↔
      (∀ (v : V) (c : G.Walk v v), c.IsHole → Even c.length) ∧
      (∀ (v : V) (c : Gᶜ.Walk v v), c.IsHole → Even c.length) := by
  refine ⟨fun h ↦ ⟨fun _ _ ↦ h.even_length_of_isHole, fun _ _ ↦ h.compl.even_length_of_isHole⟩,
    ?_⟩
  rintro ⟨hg, hc⟩ n hn ho
  constructor <;> intro e <;>
    obtain ⟨v, p, hp, hi, rfl⟩ := (cycleGraph_isIndContained_iff (by omega)).1 e
  · exact Nat.not_even_iff_odd.2 ho (hg v p (Walk.isHole_iff_isInduced.2 ⟨hp, hi, by omega⟩))
  · exact Nat.not_even_iff_odd.2 ho (hc v p (Walk.isHole_iff_isInduced.2 ⟨hp, hi, by omega⟩))

end SimpleGraph
