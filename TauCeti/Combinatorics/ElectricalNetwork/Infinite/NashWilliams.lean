/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import TauCeti.Combinatorics.ElectricalNetwork.NashWilliams
import TauCeti.Combinatorics.SimpleGraph.Ray
import TauCeti.Data.Sym.Sym2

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

* C. St. J. A. Nash-Williams, *Random walk and electric currents in networks*, Proc. Cambridge
  Philos. Soc. 55 (1959), 181–194.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  (2.14), p. 37.
-/

public section

open Finset Function
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*}

/-! ### Reduction from infinite cutsets to a finite wired network -/

/-- The vertices reachable from `a` without crossing a cutset `cut` separating `a` from infinity
form a finite set. -/
private theorem finite_reachable_deleteEdges {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    {a : V} {cut : Finset (Sym2 V)}
    (hcut : ∀ p : ℕ → V, p 0 = a → Function.Injective p →
      (∀ n, N.graph.Adj (p n) (p (n + 1))) → ∃ n, s(p n, p (n + 1)) ∈ cut) :
    {v | (N.graph.deleteEdges (cut : Set (Sym2 V))).Reachable a v}.Finite := by
  by_contra hinf
  have hlf' : ∀ x, {y | (N.graph.deleteEdges (cut : Set (Sym2 V))).Adj x y}.Finite := fun x =>
    (hlf.finite_adj x).subset fun _ h => (SimpleGraph.deleteEdges_adj.1 h).1
  obtain ⟨p, hp0, hpinj, hpadj⟩ :=
    (N.graph.deleteEdges (cut : Set (Sym2 V))).exists_ray_of_infinite_reachable hlf' hinf
  obtain ⟨n, hn⟩ := hcut p hp0 hpinj fun n => (SimpleGraph.deleteEdges_adj.1 (hpadj n)).1
  exact (SimpleGraph.deleteEdges_adj.1 (hpadj n)).2 hn

/-- Every cutset separating `a` from infinity in a locally finite network whose component at `a`
is infinite has strictly positive total conductance. -/
private theorem sum_edgeCond_pos_of_cut {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    {a : V} (hinf : {v | N.graph.Reachable a v}.Infinite) {cut : Finset (Sym2 V)}
    (hcut : ∀ p : ℕ → V, p 0 = a → Function.Injective p →
      (∀ n, N.graph.Adj (p n) (p (n + 1))) → ∃ n, s(p n, p (n + 1)) ∈ cut) :
    0 < ∑ e ∈ cut, N.edgeCond e := by
  obtain ⟨p, hp0, hpinj, hpadj⟩ := N.graph.exists_ray_of_infinite_reachable hlf.finite_adj hinf
  obtain ⟨n, hn⟩ := hcut p hp0 hpinj hpadj
  have hpos : 0 < N.edgeCond s(p n, p (n + 1)) := by
    rw [edgeCond_mk]
    exact N.cond_pos_of_adj (hpadj n)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun e _ => N.edgeCond_nonneg e) hn)

/-- Lifting a pair whose endpoints lie in `S` to `Sym2 (Option S)`. -/
private def liftPair [DecidableEq V] (S : Finset V) : Sym2 V → Sym2 (Option S) :=
  Sym2.map fun x => if hx : x ∈ S then some ⟨x, hx⟩ else none

/-- Any walk in `N.wired S` from a vertex reachable from `a` without crossing `cut` to `none`
must cross `cut.image (liftPair S)` whenever `S` contains that component and both endpoints of
every pair in `cut`. -/
private theorem exists_mem_edges_wired_of_cut [DecidableEq V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) {a : V} {cut : Finset (Sym2 V)} {S : Finset V}
    (hKS : ∀ v, (N.graph.deleteEdges (cut : Set (Sym2 V))).Reachable a v → v ∈ S)
    (hEnd : ∀ e ∈ cut, ∀ x ∈ e, x ∈ S)
    {u : S} (hu : (N.graph.deleteEdges (cut : Set (Sym2 V))).Reachable a u.val)
    (p : (N.wired S).graph.Walk (some u) none) :
    ∃ e ∈ p.edges, e ∈ cut.image (liftPair S) := by
  by_contra hno
  push Not at hno
  -- Induct along the wired walk: every visited vertex remains reachable from `a` in `G \ cut`.
  have hloop : ∀ (w z : Option S) (q : (N.wired S).graph.Walk w z),
      z = none → (∀ e ∈ q.edges, e ∉ cut.image (liftPair S)) →
      ∀ (x : S), w = some x →
        (N.graph.deleteEdges (cut : Set (Sym2 V))).Reachable a x.val → False := by
    intro w z q
    induction q with
    | nil => intro hz _ x hx _; exact Option.some_ne_none x (hx.symm.trans hz)
    | @cons v₁ v₂ _ hstep r ih =>
      intro hz hq x hv₁ hx
      subst hv₁
      have hne : s(some x, v₂) ∉ cut.image (liftPair S) :=
        hq _ (List.mem_cons_self ..)
      cases v₂ with
      -- Reaching `none` yields an edge leaving `S` without crossing `cut`, contradicting `hKS`.
      | none =>
        have hpos : 0 < (N.wired S).cond (some x) none := (N.wired S).cond_pos_of_adj hstep
        obtain ⟨y, hyS, hypos⟩ := (wired_cond_some_none_pos_iff hlf S x).1 hpos
        have hxy : x.val ≠ y := fun hEq => hyS (hEq ▸ x.property)
        have hnotcut : s(x.val, y) ∉ cut := fun hmem =>
          hyS (hEnd _ hmem y (Sym2.mem_mk_right x.val y))
        have hyK : (N.graph.deleteEdges (cut : Set (Sym2 V))).Reachable a y :=
          hx.trans (SimpleGraph.Adj.reachable
            (SimpleGraph.deleteEdges_adj.2 ⟨N.graph_adj.2 ⟨hxy, hypos⟩, hnotcut⟩))
        exact hyS (hKS y hyK)
      -- Stepping inside `S` lifts to an un-cut edge of `N`, preserving reachability from `a`.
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
        have hzK : (N.graph.deleteEdges (cut : Set (Sym2 V))).Reachable a z.val :=
          hx.trans (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.2 ⟨hstepN, hnotcut⟩))
        exact ih hz (fun e he => hq e (List.mem_cons_of_mem _ he)) z rfl hzK
  exact hloop (some u) none p rfl hno u rfl hu

/-- `liftPair S` is injective on pairs whose endpoints both lie in `S`. -/
private theorem liftPair_inj [DecidableEq V] {S : Finset V} {e₁ e₂ : Sym2 V}
    (h₁ : ∀ x ∈ e₁, x ∈ S) (h₂ : ∀ x ∈ e₂, x ∈ S) (hEq : liftPair S e₁ = liftPair S e₂) :
    e₁ = e₂ := by
  have hinj : Set.InjOn (fun x => if hx : x ∈ S then some (⟨x, hx⟩ : S) else none) (S : Set V) := by
    intro x hx y hy h
    have hx' : x ∈ S := hx
    have hy' : y ∈ S := hy
    simpa [hx', hy'] using h
  exact hinj.sym2Map (Set.mem_sym2_iff_subset.2 h₁) (Set.mem_sym2_iff_subset.2 h₂) hEq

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
  have hKfin : ∀ k, {v | (N.graph.deleteEdges (cuts k : Set (Sym2 V))).Reachable a v}.Finite :=
    fun k => finite_reachable_deleteEdges hlf (hcut k)
  -- Enclose every cut's finite component and endpoints inside a single finite set `S`.
  let S : Finset V :=
    insert a (F.biUnion fun k => (hKfin k).toFinset ∪ (cuts k).biUnion Sym2.toFinset)
  have haS : a ∈ S := Finset.mem_insert_self a _
  have hKS : ∀ k ∈ F, ∀ v,
      (N.graph.deleteEdges (cuts k : Set (Sym2 V))).Reachable a v → v ∈ S := fun k hk v hv =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨k, hk,
      Finset.mem_union_left _ ((hKfin k).mem_toFinset.2 hv)⟩)
  have hEnd : ∀ k ∈ F, ∀ e ∈ cuts k, ∀ x ∈ e, x ∈ S := fun k hk e he x hx =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨k, hk,
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, Sym2.mem_toFinset.2 hx⟩)⟩)
  -- Push the pairwise disjoint cutsets into `N.wired S` via `liftPair S`.
  let wCuts : F → Finset (Sym2 (Option S)) := fun k => (cuts k).image (liftPair S)
  have hdisjW : Pairwise (Disjoint on wCuts) := by
    intro i j hij
    refine Finset.disjoint_left.2 fun e' hi hj => ?_
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨e₂, he₂, hEq⟩ := Finset.mem_image.1 hj
    have he12 : e₁ = e₂ := liftPair_inj (hEnd i i.property _ he₁) (hEnd j j.property _ he₂) hEq.symm
    exact Finset.disjoint_left.1 (hdisj (fun h => hij (Subtype.ext h))) he₁ (he12 ▸ he₂)
  have hcutW : ∀ k : F, ∀ p : (N.wired S).graph.Walk (some ⟨a, haS⟩) none,
      ∃ e ∈ p.edges, e ∈ wCuts k := fun k p =>
    exists_mem_edges_wired_of_cut hlf (hKS k k.property) (hEnd k k.property) .rfl p
  have hsumEq : ∀ k : F, ∑ e ∈ wCuts k, (N.wired S).edgeCond e = ∑ e ∈ cuts k, N.edgeCond e :=
    fun k => sum_edgeCond_image_liftPair (hEnd k k.property)
  -- Apply the finite Nash-Williams bound in `N.wired S` and convert to `ℝ≥0∞`.
  have hNW := (N.wired S).sum_inv_le_effResistance (N.wired_connected hlf hconn S).preconnected
    wCuts hdisjW hcutW (a := some ⟨a, haS⟩) (z := none)
  have hreal : ∑ k ∈ F, (∑ e ∈ cuts k, N.edgeCond e)⁻¹ ≤ N.wiredResistance S a := by
    rw [N.wiredResistance_of_mem haS, ← Finset.sum_coe_sort F]
    simpa only [hsumEq] using hNW
  have hinf : {v | N.graph.Reachable a v}.Infinite :=
    Set.infinite_univ.mono fun v _ => hconn.preconnected a v
  have hconv : ∑ k ∈ F, (∑ e ∈ cuts k, ENNReal.ofReal (N.edgeCond e))⁻¹ =
      ENNReal.ofReal (∑ k ∈ F, (∑ e ∈ cuts k, N.edgeCond e)⁻¹) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => inv_nonneg.2
      (Finset.sum_nonneg fun e _ => N.edgeCond_nonneg e)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => N.edgeCond_nonneg e,
      ENNReal.ofReal_inv_of_pos (sum_edgeCond_pos_of_cut hlf hinf (hcut k))]
  rw [hconv]
  exact (ENNReal.ofReal_le_ofReal hreal).trans (N.wiredResistance_le_resistanceToInfty S a)

/-- **The Nash-Williams criterion** (Nash-Williams 1959; Lyons & Peres 2016, (2.14)): on a locally
finite connected network on an infinite vertex type, pairwise disjoint finite sets of unordered
pairs, each meeting every infinite simple path from `a`, bound `N.resistanceToInfty a` from below
by the sum of the inverses of their conductances. -/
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
