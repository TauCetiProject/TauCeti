/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic
import TauCeti.Combinatorics.SimpleGraph.Ray

/-!
# Cutsets of infinite electrical networks

Foundational cutset positivity lemma for the Nash-Williams criterion on infinite electrical
networks: in a locally finite network whose reachable component at a vertex `a` is infinite, every
finite cutset meeting each infinite simple (injective) path from `a` carries strictly positive total
conductance.

## Main results

* `TauCeti.ElectricalNetwork.sum_edgeCond_pos_of_cut`: in a locally finite network whose reachable
  component at `a` is infinite, a finite set of unordered pairs meeting every infinite simple
  (injective) path from `a` has strictly positive total conductance.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Section 2.5.
-/

public section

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

end TauCeti.ElectricalNetwork
