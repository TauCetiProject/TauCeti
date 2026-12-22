/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic
import TauCeti.Combinatorics.SimpleGraph.Ray
import TauCeti.Data.Sym.Sym2

/-!
# Cutsets of infinite electrical networks and the wired network

Foundational lemmas for the Nash-Williams criterion on infinite electrical networks: every cutset
separating a vertex `a` from infinity carries positive conductance, and a cutset whose pairs have
both endpoints in a finite set `S` transfers to `N.wired S` with the same total conductance.

## Main definitions

* `TauCeti.ElectricalNetwork.wiredLiftPair`: lifts an unordered pair of vertices of `V` to the
  vertex type `Option S` of the wired network on `S`.

## Main results

* `TauCeti.ElectricalNetwork.sum_edgeCond_pos_of_cut`: a cutset meeting every infinite simple
  (injective) path from `a` has strictly positive total conductance when the component of `a` is
  infinite.
* `TauCeti.ElectricalNetwork.wiredLiftPair_injOn`: `wiredLiftPair S` is injective on unordered
  pairs with both endpoints in `S`.
* `TauCeti.ElectricalNetwork.wired_edgeCond_wiredLiftPair`: lifting a pair with endpoints in `S`
  to `N.wired S` preserves its conductance.
* `TauCeti.ElectricalNetwork.sum_edgeCond_wiredLiftPair_image`: lifting a cutset with endpoints
  in `S` to `N.wired S` preserves its total conductance.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Section 2.5.
-/

public section

open Finset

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
  have hpos : 0 < N.edgeCond s(p n, p (n + 1)) := by
    rw [edgeCond_mk]
    exact N.cond_pos_of_adj (hpadj n)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun e _ => N.edgeCond_nonneg e) hn)

/-- Lift an unordered pair of vertices of `V` to `Option S` (the vertex type of the wired
network on `S`), sending vertices of `S` to `some` and all others to the wired vertex `none`. -/
def wiredLiftPair [DecidableEq V] (S : Finset V) : Sym2 V → Sym2 (Option S) :=
  Sym2.map fun x => if hx : x ∈ S then some ⟨x, hx⟩ else none

/-- Unfolding lemma for `wiredLiftPair`. -/
theorem wiredLiftPair_def [DecidableEq V] (S : Finset V) :
    wiredLiftPair S = Sym2.map fun x => if hx : x ∈ S then some ⟨x, hx⟩ else none :=
  (rfl)

/-- Value of `wiredLiftPair S` on an unordered pair `s(x, y)`. -/
@[simp]
theorem wiredLiftPair_mk [DecidableEq V] (S : Finset V) (x y : V) :
    wiredLiftPair S s(x, y) =
      s(if hx : x ∈ S then some ⟨x, hx⟩ else none, if hy : y ∈ S then some ⟨y, hy⟩ else none) :=
  (rfl)

/-- `wiredLiftPair S` is injective on unordered pairs with both endpoints in `S`. -/
theorem wiredLiftPair_injOn [DecidableEq V] (S : Finset V) :
    Set.InjOn (wiredLiftPair S) (S : Set V).sym2 := by
  unfold wiredLiftPair
  refine Set.InjOn.sym2Map fun x hx y hy h => ?_
  have hx' : x ∈ S := hx
  have hy' : y ∈ S := hy
  simpa [hx', hy'] using h

/-- Lifting an unordered pair with both endpoints in `S` to `N.wired S` preserves its
conductance. -/
theorem wired_edgeCond_wiredLiftPair [DecidableEq V] {N : ElectricalNetwork V} {S : Finset V}
    {e : Sym2 V} (he : ∀ x ∈ e, x ∈ S) :
    (N.wired S).edgeCond (wiredLiftPair S e) = N.edgeCond e := by
  induction e with | _ x y =>
  simp [he x (Sym2.mem_mk_left ..), he y (Sym2.mem_mk_right ..)]

/-- The total conductance of `cut.image (wiredLiftPair S)` in `N.wired S` equals that of `cut`
in `N` when both endpoints of every pair in `cut` lie in `S`. -/
theorem sum_edgeCond_wiredLiftPair_image [DecidableEq V] {N : ElectricalNetwork V}
    {S : Finset V} {cut : Finset (Sym2 V)} (hEnd : ∀ e ∈ cut, ∀ x ∈ e, x ∈ S) :
    ∑ e' ∈ cut.image (wiredLiftPair S), (N.wired S).edgeCond e' = ∑ e ∈ cut, N.edgeCond e := by
  rw [Finset.sum_image ((wiredLiftPair_injOn S).mono fun e he =>
    Set.mem_sym2_iff_subset.2 (hEnd e he))]
  exact Finset.sum_congr rfl fun e he => wired_edgeCond_wiredLiftPair (hEnd e he)

end TauCeti.ElectricalNetwork
