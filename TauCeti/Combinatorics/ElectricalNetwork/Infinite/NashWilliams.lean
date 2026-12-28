/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic
import TauCeti.Combinatorics.ElectricalNetwork.NashWilliams
import TauCeti.Combinatorics.SimpleGraph.Ray

/-!
# The Nash-Williams inequality for infinite electrical networks

A finite set of unordered pairs of vertices separates a vertex `a` from infinity when it meets
every infinite simple (injective) path from `a`. On a locally finite preconnected network with
infinitely many vertices, pairwise disjoint finite sets that separate `a` from infinity bound the
resistance from `a` to infinity from below by the sum of the inverses of their conductances. Already
a single such set gives a bound, so the resistance to infinity is infinite as soon as finite sets of
arbitrarily small total conductance separate `a` from infinity.

## Main results

* `TauCeti.ElectricalNetwork.sum_edgeCond_pos_of_cut`: in a locally finite network whose reachable
  component at `a` is infinite, a finite set of unordered pairs meeting every infinite simple
  (injective) path from `a` has strictly positive total conductance.
* `TauCeti.ElectricalNetwork.tsum_inv_le_resistanceToInfty`: the Nash-Williams inequality
  for the resistance to infinity.
* `TauCeti.ElectricalNetwork.inv_sum_edgeCond_le_resistanceToInfty`: its case of a single set.
* `TauCeti.ElectricalNetwork.resistanceToInfty_eq_top_of_forall_exists_cut`: the resistance to
  infinity is infinite if finite sets of arbitrarily small total conductance separate `a` from
  infinity.

## References

* C. St. J. A. Nash-Williams, *Random walk and electric currents in networks*, Proc. Cambridge
  Philos. Soc. 55 (1959), 181–194.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Section 2.5.
-/

public section

open scoped ENNReal Function

namespace TauCeti.ElectricalNetwork

variable {V : Type*}

/-- Every finite set of unordered pairs meeting each infinite simple (injective) path from `a`
has strictly positive total conductance in a locally finite network whose component at `a` is
infinite. -/
theorem sum_edgeCond_pos_of_cut {N : ElectricalNetwork V} (hlf : N.IsLocallyFiniteNetwork)
    {a : V} (hinf : {v | N.graph.Reachable a v}.Infinite) {cut : Finset (Sym2 V)}
    (hcut : ∀ p : ℕ → V, p 0 = a → Function.Injective p →
      (∀ n, N.graph.Adj (p n) (p (n + 1))) → ∃ n, s(p n, p (n + 1)) ∈ cut) :
    0 < ∑ e ∈ cut, N.edgeCond e := by
  obtain ⟨p, hp0, hpinj, hpadj⟩ := N.graph.exists_ray_of_infinite_reachable hlf.finite_adj hinf
  obtain ⟨n, hn⟩ := hcut p hp0 hpinj hpadj
  exact Finset.sum_pos' (fun e _ => N.edgeCond_nonneg e)
    ⟨_, hn, N.edgeCond_pos_of_mem_edgeSet (N.graph.mem_edgeSet.2 (hpadj n))⟩

/-- If `S` contains every vertex that `a` reaches in `N` without the pairs of `cut`, then every walk
from `a` to the merged vertex in `N.wired S` uses a pair of `cut`. -/
private theorem exists_mem_edges_mem_image_wiredLiftPair [DecidableEq V] {N : ElectricalNetwork V}
    {a : V} {cut : Finset (Sym2 V)} {S : Finset V} (ha : a ∈ S)
    (hS : ∀ v, (N.graph.deleteEdges (cut : Set (Sym2 V))).Reachable a v → v ∈ S)
    (p : (N.wired S).graph.Walk (some ⟨a, ha⟩) none) :
    ∃ e ∈ p.edges, e ∈ cut.image S.wiredLiftPair := by
  -- The walk has a step from a vertex `x` that `a` reaches to a vertex that `a` does not reach.
  obtain ⟨d, hd, ⟨x, hx, hax⟩, hdK⟩ := p.exists_boundary_dart
    {v | ∃ x : S, some x = v ∧ (N.graph.deleteEdges (cut : Set (Sym2 V))).Reachable a x}
    ⟨⟨a, ha⟩, rfl, .rfl⟩ (by simp)
  obtain ⟨y, hxy, hy⟩ : ∃ y, N.graph.Adj x y ∧
      (if h : y ∈ S then some ⟨y, h⟩ else none) = d.snd := by
    have hadj := d.adj
    rw [← hx, graph_adj] at hadj
    rcases hz : d.snd with _ | z
    · rw [hz, wired_cond_some_none] at hadj
      obtain ⟨⟨y, hyS⟩, hy⟩ : ∃ y : ↥((↑S : Set V)ᶜ), N.cond x y ≠ 0 := by
        by_contra! h
        simp [h] at hadj
      exact ⟨y, N.graph_adj.2 ⟨fun h => hyS (h ▸ x.property), (N.nonneg _ _).lt_of_ne' hy⟩,
        dite_eq_right hyS⟩
    · rw [hz, wired_cond_some_some] at hadj
      exact ⟨z, N.graph_adj.2 ⟨fun h => hadj.1 (congrArg some (Subtype.ext h)), hadj.2⟩,
        dite_eq_left z.property⟩
  by_contra! hno
  have hcut : s(↑x, y) ∉ cut := fun h =>
    hno d.edge (SimpleGraph.Walk.edge_mem_edges_of_mem_darts hd) <| Finset.mem_image.2 ⟨_, h, by
      rw [Finset.wiredLiftPair_mk, hy, dite_eq_left x.property, hx, d.sym2Mk_fst_snd]⟩
  have hay := hax.trans (SimpleGraph.deleteEdges_adj.2 ⟨hxy, hcut⟩).reachable
  exact hdK ⟨⟨y, hS y hay⟩, by rw [← hy, dite_eq_left], hay⟩

/-- **The Nash-Williams inequality**: on a locally finite preconnected network with infinitely many
vertices, pairwise disjoint finite sets of unordered pairs that each meet every infinite simple
(injective) path from `a` bound the resistance from `a` to infinity from below by the sum of the
inverses of their total conductances, in `[0, ∞]`. -/
theorem tsum_inv_le_resistanceToInfty [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) (hconn : N.graph.Preconnected) {a : V} {ι : Type*}
    (cuts : ι → Finset (Sym2 V)) (hdisj : Pairwise (Disjoint on cuts))
    (hcut : ∀ k (p : ℕ → V), p 0 = a → Function.Injective p →
      (∀ n, N.graph.Adj (p n) (p (n + 1))) → ∃ n, s(p n, p (n + 1)) ∈ cuts k) :
    ∑' k, (∑ e ∈ cuts k, ENNReal.ofReal (N.edgeCond e))⁻¹ ≤ N.resistanceToInfty a := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have hinf : {v | N.graph.Reachable a v}.Infinite := Set.infinite_univ.mono fun v _ => hconn a v
  have hfin k := N.graph.finite_reachable_deleteEdges hlf.finite_adj (hcut k)
  -- `S` contains `a`, the vertices that `a` reaches without `cuts k`, and the ends of `cuts k`.
  let S : Finset V :=
    insert a (F.biUnion fun k => (hfin k).toFinset ∪ (cuts k).biUnion Sym2.toFinset)
  have ha : a ∈ S := Finset.mem_insert_self a _
  have hsub (k : F) : (hfin k).toFinset ∪ (cuts k).biUnion Sym2.toFinset ⊆ S :=
    (Finset.subset_biUnion_of_mem (fun k => (hfin k).toFinset ∪ (cuts k).biUnion Sym2.toFinset)
      k.property).trans (Finset.subset_insert a _)
  have hreach (k : F) (v : V) (hv : (N.graph.deleteEdges (cuts k)).Reachable a v) : v ∈ S :=
    hsub k (Finset.mem_union_left _ ((hfin k).mem_toFinset.2 hv))
  have hEnd (k : F) : (cuts k : Set (Sym2 V)) ⊆ (S : Set V).sym2 := fun e he =>
    Set.mem_sym2_iff_subset.2 fun x hx => hsub k <| Finset.mem_union_right _ <|
      Finset.mem_biUnion.2 ⟨e, he, Sym2.mem_toFinset.2 hx⟩
  have hdisjS : Pairwise (Disjoint on fun k : F => (cuts k).image S.wiredLiftPair) := by
    intro i j hij
    rw [Function.onFun, ← Finset.disjoint_coe, Finset.coe_image, Finset.coe_image]
    exact (Finset.disjoint_coe.2 (hdisj (Subtype.coe_ne_coe.2 hij))).image S.wiredLiftPair_injOn
      (hEnd i) (hEnd j)
  calc ∑ k ∈ F, (∑ e ∈ cuts k, ENNReal.ofReal (N.edgeCond e))⁻¹
      = ENNReal.ofReal (∑ k : F,
          (∑ e ∈ (cuts k).image S.wiredLiftPair, (N.wired S).edgeCond e)⁻¹) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => inv_nonneg.2
          (Finset.sum_nonneg fun e _ => (N.wired S).edgeCond_nonneg e), ← Finset.sum_coe_sort F]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [N.sum_edgeCond_wiredLiftPair_image (hEnd k), ENNReal.ofReal_inv_of_pos
          (sum_edgeCond_pos_of_cut hlf hinf (hcut k)),
          ENNReal.ofReal_sum_of_nonneg fun e _ => N.edgeCond_nonneg e]
    _ ≤ ENNReal.ofReal (N.wiredResistance S a) := by
        rw [N.wiredResistance_of_mem ha]
        exact ENNReal.ofReal_le_ofReal <| (N.wired S).sum_inv_le_effResistance
          (connected_wired hconn (fun x => hlf.summable x) S.exists_notMem).preconnected _ hdisjS
            fun k p =>
              exists_mem_edges_mem_image_wiredLiftPair ha (hreach k) p
    _ ≤ N.resistanceToInfty a := N.ofReal_wiredResistance_le_resistanceToInfty S a

/-- **The Nash-Williams inequality for a single set**: on a locally finite preconnected network with
infinitely many vertices, if a finite set of unordered pairs meets every infinite simple (injective)
path from `a`, then the inverse of its total conductance is at most the resistance from `a` to
infinity. -/
theorem inv_sum_edgeCond_le_resistanceToInfty [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) (hconn : N.graph.Preconnected) {a : V} {cut : Finset (Sym2 V)}
    (hcut : ∀ p : ℕ → V, p 0 = a → Function.Injective p →
      (∀ n, N.graph.Adj (p n) (p (n + 1))) → ∃ n, s(p n, p (n + 1)) ∈ cut) :
    (∑ e ∈ cut, ENNReal.ofReal (N.edgeCond e))⁻¹ ≤ N.resistanceToInfty a := by
  simpa using tsum_inv_le_resistanceToInfty hlf hconn (fun _ : Unit ↦ cut)
    Subsingleton.pairwise fun _ ↦ hcut

/-- On a locally finite preconnected network with infinitely many vertices, if finite sets of
unordered pairs of arbitrarily small total conductance meet every infinite simple (injective) path
from `a`, then the resistance from `a` to infinity is infinite. -/
theorem resistanceToInfty_eq_top_of_forall_exists_cut [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) (hconn : N.graph.Preconnected) {a : V}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ cut : Finset (Sym2 V),
      ∑ e ∈ cut, ENNReal.ofReal (N.edgeCond e) ≤ ε ∧ ∀ p : ℕ → V, p 0 = a → Function.Injective p →
        (∀ n, N.graph.Adj (p n) (p (n + 1))) → ∃ n, s(p n, p (n + 1)) ∈ cut) :
    N.resistanceToInfty a = ∞ := by
  rw [← ENNReal.inv_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) zero_le
  obtain ⟨cut, hle, hcut⟩ := h ε hε
  rw [zero_add]
  exact (ENNReal.inv_le_iff_inv_le.1
    (inv_sum_edgeCond_le_resistanceToInfty hlf hconn hcut)).trans hle

end TauCeti.ElectricalNetwork
