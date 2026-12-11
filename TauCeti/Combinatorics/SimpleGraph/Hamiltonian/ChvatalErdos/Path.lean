/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.ChvatalErdos.Basic
public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Basic
import TauCeti.Combinatorics.SimpleGraph.Clique.UniversalVertex
import TauCeti.Combinatorics.SimpleGraph.Connectivity.UniversalVertex

/-!
# The Chvátal–Erdős condition for Hamiltonian paths

A nonempty finite graph whose independence number is at most its vertex connectivity plus one
has a Hamiltonian path. Together with the cycle theorem, this gives sufficient conditions for
spanning paths and cycles in terms of independence and connectivity.

Adjoining a universal vertex preserves the independence number and raises the connectivity by
one. The cycle theorem then applies, and deleting the new vertex gives the desired path.

## References

* Chvátal and Erdős, 1972, for the independence-connectivity criterion.
* Diestel, *Graph Theory*, Proposition 10.1.2, p. 325, for the cycle theorem.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Finite V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}

/-- **The Chvátal–Erdős condition for a Hamiltonian path.** A nonempty finite graph whose
independence number is at most its vertex connectivity plus one has a Hamiltonian path. -/
theorem exists_isHamiltonian_walk_of_indepNum_le
    (h : (G.indepNum : ℕ∞) ≤ G.vertexConnectivity + 1) :
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  classical
  let := Fintype.ofFinite V
  by_cases hn : Fintype.card V ≤ 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn
    exact ⟨Classical.arbitrary V, Classical.arbitrary V, .nil, Walk.IsHamiltonian.of_subsingleton⟩
  -- Complementing the embedded complement adjoins a universal vertex at `none`.
  let H : SimpleGraph (Option V) := (Gᶜ.map Function.Embedding.some)ᶜ
  let f : G ↪g H := Embedding.complEquiv.symm
    ⟨Function.Embedding.some, by simp only [H, compl_compl, map_adj_apply, implies_true]⟩
  -- Both directions of complEquiv retain the underlying embedding, so f coerces
  -- definitionally to some and the standard range-complement identity applies.
  have hrange : Set.range f = {none}ᶜ := (Set.isCompl_range_some_none V).eq_compl
  let e : G ≃g H.induce {none}ᶜ := by
    rw [← hrange]
    exact f.isoInduceRange
  have hu : H.IsUniversal none := by
    intro w hw
    cases w <;> simp_all [H, compl_adj, map_adj']
  have hH : H.IsHamiltonian := by
    apply isHamiltonian_of_indepNum_le_vertexConnectivity (by rw [Fintype.card_option]; omega)
    rw [hu.vertexConnectivity_eq, e.vertexConnectivity_eq,
      ← hu.indepNum_induce_compl_singleton, ← indepNum_congr e]
    exact h
  exact f.exists_isHamiltonian_walk_of_range_eq_compl hrange hH

end SimpleGraph
