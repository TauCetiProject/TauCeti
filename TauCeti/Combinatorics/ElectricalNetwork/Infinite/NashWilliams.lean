/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic
public import TauCeti.Combinatorics.ElectricalNetwork.NashWilliams

/-!
# The Nash-Williams criterion for infinite electrical networks

On a locally finite connected electrical network `N` on an infinite vertex type `V`, any family
`cuts : ι → Finset (Sym2 V)` of pairwise disjoint finite cutsets separating a vertex `a` from
infinity bounds the effective resistance to infinity from below:
`∑' k, (∑ e ∈ cuts k, ENNReal.ofReal (N.edgeCond e))⁻¹ ≤ N.resistanceToInfty a`.

## Main results

* `TauCeti.ElectricalNetwork.tsum_inv_le_resistanceToInfty`: the Nash-Williams lower bound on
  `N.resistanceToInfty a` for an arbitrary family of pairwise disjoint finite cutsets separating
  `a` from infinity.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  (2.14), p. 37.
-/

public section

open Finset Function
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*}

/-! ### Rays in locally finite graphs -/

/-- Vertices reachable from `x` in `G` by a walk that avoids every vertex in `forbid`. -/
private def ReachableAvoiding (G : SimpleGraph V) (forbid : Set V) (x : V) : Set V :=
  {v | ∃ p : G.Walk x v, ∀ u ∈ p.support, u ∉ forbid}

/-- One step of König's lemma: if infinitely many vertices are reachable from `x` avoiding `forbid`
in a locally finite graph, some neighbor `y ∉ insert x forbid` has infinitely many vertices
reachable from it avoiding `insert x forbid`. -/
private theorem exists_adj_infinite_reachableAvoiding {G : SimpleGraph V}
    (hlf : ∀ x, {y | G.Adj x y}.Finite) {forbid : Set V} {x : V}
    (hinf : (ReachableAvoiding G forbid x).Infinite) :
    ∃ y, G.Adj x y ∧ y ∉ insert x forbid ∧ (ReachableAvoiding G (insert x forbid) y).Infinite := by
  classical
  let nbrs : Set V := {y | G.Adj x y ∧ y ∉ insert x forbid}
  have hsub : ReachableAvoiding G forbid x \ {x} ⊆
      ⋃ y ∈ nbrs, ReachableAvoiding G (insert x forbid) y := by
    rintro v ⟨⟨p, hp⟩, hvx⟩
    have hvne : v ≠ x := hvx
    obtain ⟨q, hq, hqsub⟩ : ∃ q : G.Walk x v, q.IsPath ∧ ∀ u ∈ q.support, u ∈ p.support :=
      ⟨p.bypass, p.bypass_isPath, fun _ hu => p.support_bypass_subset_support hu⟩
    cases q with
    | nil => exact absurd rfl hvne
    | @cons _ y _ hxy r =>
      have hnodup : (x :: r.support).Nodup := hq.support_nodup
      have hxnr : x ∉ r.support := (List.nodup_cons.1 hnodup).1
      have hravoid : ∀ u ∈ r.support, u ∉ insert x forbid := by
        intro u hu
        rintro (rfl | huf)
        · exact hxnr hu
        · exact hp u (hqsub u (List.mem_cons_of_mem x hu)) huf
      exact Set.mem_biUnion ⟨hxy, hravoid y r.start_mem_support⟩ ⟨r, hravoid⟩
  have hfin : nbrs.Finite := (hlf x).subset fun _ h => h.1
  by_contra hno
  push Not at hno
  exact (hinf.sdiff (Set.finite_singleton x))
    ((hfin.biUnion fun y hy => hno y hy.1 hy.2).subset hsub)

/-- König's lemma for locally finite graphs: if the connected component of `a` is infinite, there
is an infinite simple path (ray) starting at `a`. -/
private theorem exists_ray_of_infinite_reachable {G : SimpleGraph V}
    (hlf : ∀ x, {y | G.Adj x y}.Finite) {a : V}
    (hinf : {v | G.Reachable a v}.Infinite) :
    ∃ p : ℕ → V, p 0 = a ∧ Function.Injective p ∧ ∀ n, G.Adj (p n) (p (n + 1)) := by
  let State :=
    {s : V × Set V // s.1 ∉ s.2 ∧ (ReachableAvoiding G s.2 s.1).Infinite}
  have h0 : (ReachableAvoiding G ∅ a).Infinite :=
    hinf.mono fun v hv => by obtain ⟨p⟩ := hv; exact ⟨p, fun _ _ h => h⟩
  let s0 : State := ⟨(a, ∅), Set.notMem_empty a, h0⟩
  let step : State → State := fun s =>
    let h := exists_adj_infinite_reachableAvoiding hlf s.property.2
    ⟨(Classical.choose h, insert s.val.1 s.val.2),
      (Classical.choose_spec h).2.1, (Classical.choose_spec h).2.2⟩
  let seq : ℕ → State := Nat.rec s0 fun _ s => step s
  have hadj : ∀ n, G.Adj (seq n).val.1 (seq (n + 1)).val.1 := fun n =>
    (Classical.choose_spec (exists_adj_infinite_reachableAvoiding hlf (seq n).property.2)).1
  have hforb : ∀ m n, m < n → (seq m).val.1 ∈ (seq n).val.2 := by
    intro m n hmn
    induction n with
    | zero => exact absurd hmn (Nat.not_lt_zero m)
    | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hmn with hlt | rfl
      · exact Set.mem_insert_of_mem _ (ih hlt)
      · exact Set.mem_insert _ _
  refine ⟨fun n => (seq n).val.1, rfl, fun m n hEq => ?_, hadj⟩
  dsimp only at hEq
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd (hEq ▸ hforb m n hlt) (seq n).property.1
  · rfl
  · exact absurd (hEq.symm ▸ hforb n m hgt) (seq m).property.1

/-! ### Reduction from infinite cutsets to a finite wired network -/

/-- The subgraph of `N.graph` obtained by deleting all edges in `cut`. -/
private def graphWithout (N : ElectricalNetwork V) (cut : Finset (Sym2 V)) : SimpleGraph V where
  Adj x y := N.graph.Adj x y ∧ s(x, y) ∉ cut
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The vertices reachable from `a` without crossing a cutset `cut` separating `a` from infinity
form a finite set. -/
private theorem finite_reachable_graphWithout {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    {a : V} {cut : Finset (Sym2 V)}
    (hcut : ∀ p : ℕ → V, p 0 = a → Function.Injective p →
      (∀ n, N.graph.Adj (p n) (p (n + 1))) → ∃ n, s(p n, p (n + 1)) ∈ cut) :
    {v | (graphWithout N cut).Reachable a v}.Finite := by
  by_contra hinf
  have hlf' : ∀ x, {y | (graphWithout N cut).Adj x y}.Finite := fun x =>
    (hlf.finite_adj x).subset fun _ h => h.1
  obtain ⟨p, hp0, hpinj, hpadj⟩ := exists_ray_of_infinite_reachable hlf' hinf
  obtain ⟨n, hn⟩ := hcut p hp0 hpinj fun n => (hpadj n).1
  exact (hpadj n).2 hn

/-- Every cutset separating `a` from infinity in a locally finite connected network on an infinite
type has strictly positive total conductance. -/
private theorem sum_edgeCond_pos_of_cut {N : ElectricalNetwork V} [Infinite V]
    (hlf : N.IsLocallyFinite) (hconn : N.graph.Connected) {a : V} {cut : Finset (Sym2 V)}
    (hcut : ∀ p : ℕ → V, p 0 = a → Function.Injective p →
      (∀ n, N.graph.Adj (p n) (p (n + 1))) → ∃ n, s(p n, p (n + 1)) ∈ cut) :
    0 < ∑ e ∈ cut, N.edgeCond e := by
  have hinf : {v | N.graph.Reachable a v}.Infinite :=
    Set.infinite_univ.mono fun v _ => hconn.preconnected a v
  obtain ⟨p, hp0, hpinj, hpadj⟩ := exists_ray_of_infinite_reachable hlf.finite_adj hinf
  obtain ⟨n, hn⟩ := hcut p hp0 hpinj hpadj
  have hpos : 0 < N.edgeCond s(p n, p (n + 1)) := by
    rw [edgeCond_mk]
    exact N.cond_pos_of_adj (hpadj n)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun e _ => N.edgeCond_nonneg e) hn)

/-- The finite set of both endpoints of an unordered pair `e : Sym2 V`. -/
private def pairFinset [DecidableEq V] : Sym2 V → Finset V :=
  Sym2.lift ⟨fun x y => {x, y}, fun x y => Finset.pair_comm x y⟩

/-- Lifting a pair whose endpoints lie in `S` to `Sym2 (Option S)`. -/
private def liftPair [DecidableEq V] (S : Finset V) : Sym2 V → Sym2 (Option S) :=
  Sym2.map fun x => if hx : x ∈ S then some ⟨x, hx⟩ else none

/-- Any walk in `N.wired S` from a vertex of `K_cut` to `none` must cross `cut.image (liftPair S)`
whenever `S` contains `K_cut` and both endpoints of every pair in `cut`. -/
private theorem exists_mem_edges_wired_of_cut [DecidableEq V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) {a : V} {cut : Finset (Sym2 V)} {S : Finset V}
    (hKS : ∀ v, (graphWithout N cut).Reachable a v → v ∈ S)
    (hEnd : ∀ e ∈ cut, ∀ x ∈ e, x ∈ S)
    {u : S} (hu : (graphWithout N cut).Reachable a u.val)
    (p : (N.wired S).graph.Walk (some u) none) :
    ∃ e ∈ p.edges, e ∈ cut.image (liftPair S) := by
  by_contra hno
  push Not at hno
  have hloop : ∀ (w z : Option S) (q : (N.wired S).graph.Walk w z),
      z = none → (∀ e ∈ q.edges, e ∉ cut.image (liftPair S)) →
      ∀ (x : S), w = some x → (graphWithout N cut).Reachable a x.val → False := by
    intro w z q
    induction q with
    | nil => intro hz _ x hx _; exact Option.some_ne_none x (hx.symm.trans hz)
    | @cons v₁ v₂ _ hstep r ih =>
      intro hz hq x hv₁ hx
      subst hv₁
      have hne : s(some x, v₂) ∉ cut.image (liftPair S) :=
        hq _ (List.mem_cons_self ..)
      cases v₂ with
      | none =>
        have hpos : 0 < (N.wired S).cond (some x) none := (N.wired S).cond_pos_of_adj hstep
        obtain ⟨y, hyS, hypos⟩ := (wired_cond_some_none_pos_iff hlf S x).1 hpos
        have hxy : x.val ≠ y := fun hEq => hyS (hEq ▸ x.property)
        have hnotcut : s(x.val, y) ∉ cut := fun hmem =>
          hyS (hEnd _ hmem y (Sym2.mem_mk_right x.val y))
        have hyK : (graphWithout N cut).Reachable a y :=
          hx.trans (SimpleGraph.Adj.reachable ⟨N.graph_adj.2 ⟨hxy, hypos⟩, hnotcut⟩)
        exact hyS (hKS y hyK)
      | some z =>
        have hstepN : N.graph.Adj x.val z.val := by
          have h := (N.wired S).graph_adj.1 hstep
          rw [wired_cond_some_some] at h
          exact N.graph_adj.2 ⟨fun hEq => h.1 (congrArg some (Subtype.ext hEq)), h.2⟩
        have hnotcut : s(x.val, z.val) ∉ cut := by
          intro hmem
          apply hne
          refine Finset.mem_image.2 ⟨s(x.val, z.val), hmem, ?_⟩
          simp [liftPair, x.property, z.property]
        have hzK : (graphWithout N cut).Reachable a z.val :=
          hx.trans (SimpleGraph.Adj.reachable ⟨hstepN, hnotcut⟩)
        exact ih hz (fun e he => hq e (List.mem_cons_of_mem _ he)) z rfl hzK
  exact hloop (some u) none p rfl hno u rfl hu

/-- `liftPair S` is injective on pairs whose endpoints both lie in `S`. -/
private theorem liftPair_inj [DecidableEq V] {S : Finset V} {e₁ e₂ : Sym2 V}
    (h₁ : ∀ x ∈ e₁, x ∈ S) (h₂ : ∀ x ∈ e₂, x ∈ S) (hEq : liftPair S e₁ = liftPair S e₂) :
    e₁ = e₂ := by
  induction e₁ with | _ x₁ y₁ =>
  induction e₂ with | _ x₂ y₂ =>
  have hx₁ := h₁ x₁ (Sym2.mem_mk_left ..)
  have hy₁ := h₁ y₁ (Sym2.mem_mk_right ..)
  have hx₂ := h₂ x₂ (Sym2.mem_mk_left ..)
  have hy₂ := h₂ y₂ (Sym2.mem_mk_right ..)
  simp only [liftPair, Sym2.map_mk, hx₁, hy₁, hx₂, hy₂, ↓reduceDIte,
    Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
    Option.some.injEq, Subtype.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Sym2.eq_swap

/-- The sum of edge conductances of `cut.image (liftPair S)` in `N.wired S` equals the sum over
`cut` in `N` when both endpoints of every pair in `cut` lie in `S`. -/
private theorem sum_edgeCond_image_liftPair [DecidableEq V] {N : ElectricalNetwork V}
    {S : Finset V} {cut : Finset (Sym2 V)} (hEnd : ∀ e ∈ cut, ∀ x ∈ e, x ∈ S) :
    ∑ e' ∈ cut.image (liftPair S), (N.wired S).edgeCond e' = ∑ e ∈ cut, N.edgeCond e := by
  rw [Finset.sum_image fun e₁ he₁ e₂ he₂ hEq => liftPair_inj (hEnd e₁ he₁) (hEnd e₂ he₂) hEq]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e with | _ x y =>
  have hx := hEnd _ he x (Sym2.mem_mk_left ..)
  have hy := hEnd _ he y (Sym2.mem_mk_right ..)
  simp [liftPair, hx, hy]

/-- On a finite subset `F` of cutsets, the finite Nash-Williams bound holds against
`N.resistanceToInfty a`. -/
private theorem sum_inv_le_resistanceToInfty_finset {N : ElectricalNetwork V} [Infinite V]
    (hlf : N.IsLocallyFinite) (hconn : N.graph.Connected) {a : V} {ι : Type*}
    (cuts : ι → Finset (Sym2 V))
    (hdisj : Pairwise fun i j => Disjoint (cuts i) (cuts j))
    (hcut : ∀ k (p : ℕ → V), p 0 = a → Function.Injective p →
      (∀ n, N.graph.Adj (p n) (p (n + 1))) → ∃ n, s(p n, p (n + 1)) ∈ cuts k)
    (F : Finset ι) :
    ∑ k ∈ F, (∑ e ∈ cuts k, ENNReal.ofReal (N.edgeCond e))⁻¹ ≤ N.resistanceToInfty a := by
  classical
  have hKfin : ∀ k, {v | (graphWithout N (cuts k)).Reachable a v}.Finite := fun k =>
    finite_reachable_graphWithout hlf (hcut k)
  let S : Finset V :=
    insert a (F.biUnion fun k => (hKfin k).toFinset ∪ (cuts k).biUnion pairFinset)
  have haS : a ∈ S := Finset.mem_insert_self a _
  have hKS : ∀ k ∈ F, ∀ v, (graphWithout N (cuts k)).Reachable a v → v ∈ S := fun k hk v hv =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨k, hk,
      Finset.mem_union_left _ ((hKfin k).mem_toFinset.2 hv)⟩)
  have hEnd : ∀ k ∈ F, ∀ e ∈ cuts k, ∀ x ∈ e, x ∈ S := by
    intro k hk e he x hx
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨k, hk,
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, ?_⟩)⟩)
    induction e with
    | _ u v =>
      rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp [pairFinset]
  let wCuts : F → Finset (Sym2 (Option S)) := fun k => (cuts k).image (liftPair S)
  have hdisjW : Pairwise (Disjoint on wCuts) := by
    intro i j hij
    refine Finset.disjoint_left.2 fun e' hi hj => ?_
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨e₂, he₂, hEq⟩ := Finset.mem_image.1 hj
    have he12 : e₁ = e₂ := liftPair_inj (hEnd i i.property _ he₁) (hEnd j j.property _ he₂) hEq.symm
    exact Finset.disjoint_left.1 (hdisj (Subtype.coe_ne_coe.2 hij)) he₁ (he12 ▸ he₂)
  have hcutW : ∀ (k : F) (p : (N.wired S).graph.Walk (some ⟨a, haS⟩) none),
      ∃ e ∈ p.edges, e ∈ wCuts k := fun k p =>
    exists_mem_edges_wired_of_cut hlf (hKS k k.property) (hEnd k k.property) .rfl p
  have hsumEq : ∀ k : F, ∑ e' ∈ wCuts k, (N.wired S).edgeCond e' = ∑ e ∈ cuts k, N.edgeCond e :=
    fun k => sum_edgeCond_image_liftPair (hEnd k k.property)
  have hNW := (N.wired S).sum_inv_le_effResistance (N.wired_connected hlf hconn S).preconnected
    wCuts hdisjW hcutW (a := some ⟨a, haS⟩) (z := none)
  have hreal : ∑ k ∈ F, (∑ e ∈ cuts k, N.edgeCond e)⁻¹ ≤ N.wiredResistance S a := by
    rw [N.wiredResistance_of_mem haS, ← Finset.sum_coe_sort F]
    simpa only [hsumEq] using hNW
  have hconv : ∑ k ∈ F, (∑ e ∈ cuts k, ENNReal.ofReal (N.edgeCond e))⁻¹ =
      ENNReal.ofReal (∑ k ∈ F, (∑ e ∈ cuts k, N.edgeCond e)⁻¹) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => inv_nonneg.2
      (Finset.sum_nonneg fun e _ => N.edgeCond_nonneg e)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => N.edgeCond_nonneg e,
      ENNReal.ofReal_inv_of_pos (sum_edgeCond_pos_of_cut hlf hconn (hcut k))]
  rw [hconv]
  exact (ENNReal.ofReal_le_ofReal hreal).trans (N.wiredResistance_le_resistanceToInfty S a)

/-- **The Nash-Williams criterion**: on a locally finite connected network on an infinite vertex
type, pairwise disjoint finite sets of unordered pairs, each meeting every infinite simple path
from `a`, bound `N.resistanceToInfty a` from below by the sum of the inverses of their
conductances. -/
theorem tsum_inv_le_resistanceToInfty {N : ElectricalNetwork V} [Infinite V]
    (hlf : N.IsLocallyFinite) (hconn : N.graph.Connected) {a : V} {ι : Type*}
    (cuts : ι → Finset (Sym2 V))
    (hdisj : Pairwise fun i j => Disjoint (cuts i) (cuts j))
    (hcut : ∀ k (p : ℕ → V), p 0 = a → Function.Injective p →
      (∀ n, N.graph.Adj (p n) (p (n + 1))) → ∃ n, s(p n, p (n + 1)) ∈ cuts k) :
    ∑' k, (∑ e ∈ cuts k, ENNReal.ofReal (N.edgeCond e))⁻¹ ≤ N.resistanceToInfty a := by
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun F => sum_inv_le_resistanceToInfty_finset hlf hconn cuts hdisj hcut F

end TauCeti.ElectricalNetwork
