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
# The Nash-Williams criterion on infinite electrical networks

A finite set of unordered pairs of vertices separates a vertex `a` from infinity when it contains
an edge of every infinite simple (injective) path from `a`. On an infinite connected locally finite
network, the resistance from `a` to infinity is at least the sum of the inverses of the total
conductances of pairwise disjoint finite sets that separate `a` from infinity. This is the
**Nash-Williams criterion**: when such a sum diverges, `R(a ↔ ∞) = ∞`.

The proof reduces to the Nash-Williams inequality on a finite network. By König's lemma, a finite
set that separates `a` from infinity leaves only finitely many vertices reachable from `a`. In the
wired network of a finite set `S` that contains these vertices and the endpoints of the separating
pairs, every walk from `a` to the merged vertex contains one of the pairs.

## Main results

* `TauCeti.ElectricalNetwork.tsum_inv_le_resistanceToInfty`: **the Nash-Williams criterion**.
* `TauCeti.ElectricalNetwork.inv_sum_edgeCond_le_resistanceToInfty`: its case of a single set.
* `TauCeti.ElectricalNetwork.resistanceToInfty_eq_top_of_forall_exists_cut`: the resistance to
  infinity is infinite if finite sets of arbitrarily small total conductance separate `a` from
  infinity.
* `TauCeti.ElectricalNetwork.exists_mem_edges_wired_of_reachable_deleteEdges`: the walks from `a`
  to the merged vertex of the wired network of `S` contain an edge of a set of pairs of vertices
  of `S`, if deleting this set leaves only vertices of `S` reachable from `a`.
* `TauCeti.ElectricalNetwork.sum_edgeCond_pos_of_cut`: in a locally finite network whose reachable
  component at `a` is infinite, a finite set of unordered pairs meeting every infinite simple
  (injective) path from `a` has strictly positive total conductance.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Section 2.5, (2.13) and (2.14).
-/

public section

open Function
open scoped ENNReal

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

/-- Let `cut` be a set of unordered pairs of vertices of the finite set `S`, and suppose that every
vertex reachable from `a` without the pairs of `cut` lies in `S`. Then every walk from `a` to the
merged vertex of the wired network of `S` contains the image of a pair of `cut`. -/
theorem exists_mem_edges_wired_of_reachable_deleteEdges [DecidableEq V] {N : ElectricalNetwork V}
    {S : Finset V} {a : S} {cut : Finset (Sym2 V)} (hS : (cut : Set (Sym2 V)) ⊆ (S : Set V).sym2)
    (hcut : ∀ v, (N.graph.deleteEdges (cut : Set (Sym2 V))).Reachable a v → v ∈ S)
    (p : (N.wired S).graph.Walk (some a) none) :
    ∃ e ∈ p.edges, e ∈ cut.image S.wiredLiftPair := by
  set G := N.graph.deleteEdges (cut : Set (Sym2 V))
  -- The walk leaves the set of the vertices reachable from `a` without the pairs of `cut`.
  obtain ⟨⟨⟨u, w⟩, huw⟩, hd, ⟨x, hx, rfl⟩, hw⟩ :=
    p.exists_boundary_dart (some '' {x : S | G.Reachable a x}) ⟨a, .rfl, rfl⟩ (by simp)
  refine ⟨_, List.mem_map_of_mem hd, Finset.mem_image.2 ?_⟩
  have hreach {y : V} (hy : 0 < N.cond x y) (hxy : x.val ≠ y) (h : s(x.val, y) ∉ cut) :
      G.Reachable a y :=
    hx.trans (SimpleGraph.deleteEdges_adj.2 ⟨N.graph_adj.2 ⟨hxy, hy⟩, h⟩).reachable
  have hpos := (N.wired S).cond_pos_of_adj huw
  rcases w with _ | y
  · -- A step to the merged vertex comes from an edge that leaves `S`, which is not in `cut`.
    rw [wired_cond_some_none] at hpos
    obtain ⟨y, hyS, hy⟩ := exists_ne_zero_of_finsum_mem_ne_zero hpos.ne'
    refine absurd (hcut y (hreach ((N.nonneg _ _).lt_of_ne' hy) (fun h ↦ hyS (h ▸ x.prop)) ?_)) hyS
    exact fun h ↦ hyS (Set.mem_sym2_iff_subset.1 (hS h) (Sym2.mem_mk_right ..))
  · by_contra! h
    refine hw ⟨y, hreach (by simpa using hpos) (fun hxy ↦ huw.ne (by rw [Subtype.ext hxy]))
      fun hc ↦ h _ hc (by simp), rfl⟩

/-- **The Nash-Williams criterion.** On an infinite connected locally finite network, let `cuts k`
be pairwise disjoint finite sets of unordered pairs, each of which contains an edge of every
infinite simple (injective) path from `a`. Then the sum of the inverses of their total conductances
is at most the resistance from `a` to infinity. In particular, the resistance is infinite when this
sum diverges. -/
theorem tsum_inv_le_resistanceToInfty [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) (hc : N.graph.Preconnected) {a : V} {ι : Type*}
    (cuts : ι → Finset (Sym2 V)) (hdisj : Pairwise (Disjoint on cuts))
    (hcut : ∀ k (p : ℕ → V), p 0 = a → Injective p →
      (∀ n, N.graph.Adj (p n) (p (n + 1))) → ∃ n, s(p n, p (n + 1)) ∈ cuts k) :
    ∑' k, (∑ e ∈ cuts k, ENNReal.ofReal (N.edgeCond e))⁻¹ ≤ N.resistanceToInfty a := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  -- `S` contains `a`, the vertices reachable from `a` without the pairs of `cuts k`, and the
  -- endpoints of these pairs, for the finitely many `k ∈ F`.
  let K (k : ι) : Set V := {v | (N.graph.deleteEdges (cuts k : Set (Sym2 V))).Reachable a v}
  have hK (k : ι) : (K k).Finite := N.graph.finite_reachable_deleteEdges hlf.finite_adj (hcut k)
  let S : Finset V := insert a (F.biUnion fun k ↦ (hK k).toFinset ∪ (cuts k).biUnion Sym2.toFinset)
  have haS : a ∈ S := Finset.mem_insert_self _ _
  have hKS {k : ι} (hk : k ∈ F) : K k ⊆ S := fun v hv ↦ Finset.mem_insert_of_mem <|
    Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_union_left _ ((hK k).mem_toFinset.2 hv)⟩
  have hES {k : ι} (hk : k ∈ F) : (cuts k : Set (Sym2 V)) ⊆ (S : Set V).sym2 := fun e he ↦
    Set.mem_sym2_iff_subset.2 fun v hv ↦ Finset.mem_insert_of_mem <| Finset.mem_biUnion.2
      ⟨k, hk, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, Sym2.mem_toFinset.2 hv⟩)⟩
  have hinf : {v | N.graph.Reachable a v}.Infinite := by
    simpa [hc a] using Set.infinite_univ (α := V)
  have hpos (k : ι) : 0 < ∑ e ∈ cuts k, N.edgeCond e := sum_edgeCond_pos_of_cut hlf hinf (hcut k)
  -- Apply the finite inequality to the images of the sets `cuts k` in the wired network of `S`.
  have hfin := (N.wired S).sum_inv_le_effResistance (a := some ⟨a, haS⟩) (z := none)
    (connected_wired hc (fun x ↦ N.isLocallyFiniteNetwork_def.1 hlf x) S.exists_notMem).preconnected
    (fun k : F ↦ (cuts k).image S.wiredLiftPair) (fun i j hij ↦ ?_)
    fun k ↦ exists_mem_edges_wired_of_reachable_deleteEdges (hES k.prop) fun v hv ↦ hKS k.prop hv
  · rw [← N.wiredResistance_of_mem haS] at hfin
    refine le_trans ?_ (N.ofReal_wiredResistance_le_resistanceToInfty S a)
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hfin)
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      inv_nonneg.2 (Finset.sum_nonneg fun e _ ↦ (N.wired S).edgeCond_nonneg e), ← F.sum_coe_sort]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [N.sum_edgeCond_wiredLiftPair_image (hES k.prop), ENNReal.ofReal_inv_of_pos (hpos k),
      ENNReal.ofReal_sum_of_nonneg fun e _ ↦ N.edgeCond_nonneg e]
  · rw [onFun, Finset.disjoint_left]
    simp only [Finset.mem_image, not_exists, not_and, forall_exists_index, and_imp]
    rintro _ e he rfl e' he' h
    obtain rfl := S.wiredLiftPair_injOn (hES j.prop he') (hES i.prop he) h
    exact Finset.disjoint_left.1 (hdisj (Subtype.coe_ne_coe.2 hij)) he he'

/-- **The Nash-Williams criterion** for a single set: on an infinite connected locally finite
network, if a finite set of unordered pairs contains an edge of every infinite simple (injective)
path from `a`, then the inverse of its total conductance is at most the resistance from `a` to
infinity. -/
theorem inv_sum_edgeCond_le_resistanceToInfty [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) (hc : N.graph.Preconnected) {a : V} {cut : Finset (Sym2 V)}
    (hcut : ∀ p : ℕ → V, p 0 = a → Injective p →
      (∀ n, N.graph.Adj (p n) (p (n + 1))) → ∃ n, s(p n, p (n + 1)) ∈ cut) :
    (∑ e ∈ cut, ENNReal.ofReal (N.edgeCond e))⁻¹ ≤ N.resistanceToInfty a := by
  simpa using tsum_inv_le_resistanceToInfty hlf hc (fun _ : Unit ↦ cut)
    Subsingleton.pairwise fun _ ↦ hcut

/-- On an infinite connected locally finite network, if finite sets of unordered pairs of
arbitrarily small total conductance contain an edge of every infinite simple (injective) path from
`a`, then the resistance from `a` to infinity is infinite. -/
theorem resistanceToInfty_eq_top_of_forall_exists_cut [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) (hc : N.graph.Preconnected) {a : V}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ cut : Finset (Sym2 V),
      ∑ e ∈ cut, ENNReal.ofReal (N.edgeCond e) ≤ ε ∧ ∀ p : ℕ → V, p 0 = a → Injective p →
        (∀ n, N.graph.Adj (p n) (p (n + 1))) → ∃ n, s(p n, p (n + 1)) ∈ cut) :
    N.resistanceToInfty a = ∞ := by
  rw [← ENNReal.inv_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) zero_le
  obtain ⟨cut, hle, hcut⟩ := h ε hε
  rw [zero_add]
  exact (ENNReal.inv_le_iff_inv_le.1 (inv_sum_edgeCond_le_resistanceToInfty hlf hc hcut)).trans hle

end TauCeti.ElectricalNetwork
