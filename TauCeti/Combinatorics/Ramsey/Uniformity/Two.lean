/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Ramsey.Basic
public import TauCeti.Combinatorics.Ramsey.Hypergraph
public import TauCeti.Combinatorics.SimpleGraph.Basic

/-!
# Graph Ramsey numbers as hypergraph Ramsey numbers

At uniformity two, colouring subsets is equivalent to colouring edges of the complete graph.
Consequently `HypergraphRamseyProp 2 f n` agrees with `RamseyProp f n`, and their least-number
invariants agree. These comparisons do not require finitely many colours: the sets of admissible
vertex counts agree even when they are empty.

## References

* S. P. Radziszowski, *Small Ramsey numbers*, Electronic Journal of Combinatorics, DS1, §1,
  for the graph and uniform hypergraph Ramsey numbers.
-/

public section

open Finset SimpleGraph

namespace TauCeti

variable {K : Type*} {f : K → ℕ} {n : ℕ}

/-- The hypergraph Ramsey property at uniformity two is the graph Ramsey property, for any
colour type and any demand, including zero and one. -/
@[simp]
theorem hypergraphRamseyProp_two_uniformity_iff : HypergraphRamseyProp 2 f n ↔ RamseyProp f n := by
  classical
  rw [hypergraphRamseyProp_iff_forall, ramseyProp_iff]
  constructor
  · intro h C
    obtain ⟨k, S, hS, hc⟩ := h (fun t ↦ C ((topEdgeSetEquivFinsetCardTwo (Fin n)).symm t))
    refine ⟨k, S, ⟨?_, hS⟩⟩
    intro x hx y hy hxy
    have hpair : #({x, y} : Finset (Fin n)) = 2 := card_pair hxy
    apply (TopEdgeLabeling.labelGraph_adj x y).mpr
    refine ⟨hxy, ?_⟩
    rw [EdgeLabeling.get_eq]
    simpa only [topEdgeSetEquivFinsetCardTwo_symm_apply_pair hxy] using
      hc _ hpair (insert_subset hx (singleton_subset_iff.mpr hy))
  · intro h c
    let C : TopEdgeLabeling (Fin n) K := fun e ↦ c (topEdgeSetEquivFinsetCardTwo (Fin n) e)
    obtain ⟨k, S, hS⟩ := h C
    refine ⟨k, S, hS.card_eq, ?_⟩
    intro t ht htS
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp ht
    obtain ⟨_, hk⟩ := (TopEdgeLabeling.labelGraph_adj x y).mp
      (hS.isClique (htS (by simp)) (htS (by simp)) hxy)
    rw [EdgeLabeling.get_eq] at hk
    simpa only [C, topEdgeSetEquivFinsetCardTwo_apply_mk] using hk

/-- Uniformity-two hypergraph Ramsey numbers equal graph Ramsey numbers, without a finiteness
assumption on the colours. -/
@[simp]
theorem hypergraphRamseyNumber_two_uniformity (f : K → ℕ) :
    hypergraphRamseyNumber 2 f = ramseyNumber f := by
  simp only [hypergraphRamseyNumber_def, ramseyNumber_def, hypergraphRamseyProp_two_uniformity_iff]

end TauCeti
