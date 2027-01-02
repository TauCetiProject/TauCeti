/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.Graphs
import TauCeti.Combinatorics.SimpleGraph.CycleGraph.Enumeration
import TauCeti.Combinatorics.SimpleGraph.Degree

/-!
# The exponential generating functions of the two-regular labelled graphs

The connected graphs on `m` labelled vertices in which every vertex has exactly two neighbours are
the cycles through all the vertices, and there are `(m - 1)! / 2` of them for `m ≥ 3`. So their
exponential generating function is `∑_{m ≥ 3} Xᵐ / (2 * m)`. These graphs are the components of the
graphs in which every vertex has exactly two neighbours, so by the exponential formula for graph
classes closed under components the exponential generating function of the latter is
`exp (∑_{m ≥ 3} Xᵐ / (2 * m))`.

## Main results

* `TauCeti.egf_natCard_connected_ncard_neighborSet_eq_two`: the exponential generating function of
  the numbers of connected graphs on `Fin m` in which every vertex has exactly two neighbours.
* `TauCeti.egf_natCard_ncard_neighborSet_eq_two`: the exponential generating function of the numbers
  of all graphs on `Fin n` in which every vertex has exactly two neighbours, over every commutative
  `ℚ`-algebra.

## References

* H. S. Wilf, *generatingfunctionology*, second edition, Academic Press, 1994, §3.9, (3.9.1),
  pp. 85–86.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Note II.22, (53), p. 133.
-/

public section

open scoped Nat

namespace TauCeti

/-- The exponential generating function of the numbers of connected graphs on `Fin m` in which every
vertex has exactly two neighbours is `∑_{m ≥ 3} Xᵐ / (2 * m)`. -/
theorem egf_natCard_connected_ncard_neighborSet_eq_two (R : Type*) [Semiring R] [Algebra ℚ R] :
    egf (fun m ↦ (Nat.card {G : SimpleGraph (Fin m) //
        G.Connected ∧ ∀ v, (G.neighborSet v).ncard = 2} : R)) =
      PowerSeries.mk fun m ↦ if 3 ≤ m then algebraMap ℚ R (1 / (2 * m)) else 0 := by
  ext m
  rw [coeff_egf, PowerSeries.coeff_mk]
  split_ifs with hm
  · have h := SimpleGraph.two_mul_natCard_connected_ncard_neighborSet_eq_two (V := Fin m) (by simpa)
    rw [Nat.card_fin] at h
    rw [← map_natCast (algebraMap ℚ R), ← map_mul]
    congr 1
    have hm0 : (m : ℚ) ≠ 0 := by positivity
    have hc := Nat.cast_ne_zero (R := ℚ).2 <|
      right_ne_zero_of_mul (h.trans_ne (m - 1).factorial_ne_zero)
    rw [← Nat.mul_factorial_pred (by omega : m ≠ 0), ← h]
    push_cast
    field_simp
  · simp [SimpleGraph.natCard_connected_ncard_neighborSet_eq_two, hm]

/-- **Two-regular labelled graphs.** The exponential generating function of the numbers of simple
graphs on `Fin n` in which every vertex has exactly two neighbours is
`exp (∑_{m ≥ 3} Xᵐ / (2 * m))`. -/
theorem egf_natCard_ncard_neighborSet_eq_two (R : Type*) [CommRing R] [Algebra ℚ R] :
    egf (fun n ↦
        (Nat.card {G : SimpleGraph (Fin n) // ∀ v, (G.neighborSet v).ncard = 2} : R)) =
      (PowerSeries.exp R).subst
        (PowerSeries.mk fun m : ℕ ↦ if 3 ≤ m then algebraMap ℚ R (1 / (2 * m)) else 0) := by
  have h := (ComponentClosedGraphClass.ofPred (fun _ G ↦ ∀ v, (G.neighborSet v).ncard = 2)
    (fun e hG w ↦ ?_) fun G ↦ ?_).egf_natCard_mem R
  · simpa only [ComponentClosedGraphClass.mem_ofPred,
      egf_natCard_connected_ncard_neighborSet_eq_two] using h
  · -- An isomorphism preserves the number of neighbours.
    rw [← hG (e.symm w)]
    exact Set.ncard_congr' (e.symm.mapNeighborSet w)
  · -- A vertex has the same number of neighbours in its component as in the whole graph.
    classical
    have hdeg (C : G.ConnectedComponent) (v : C.supp) :
        ((G.induce C.supp).neighborSet v).ncard = (G.neighborSet v).ncard := by
      rw [SimpleGraph.ncard_neighborSet, SimpleGraph.ncard_neighborSet, C.degree_induce_supp]
    simp only [hdeg]
    exact ⟨fun h C v ↦ h v, fun h v ↦
      h (G.connectedComponentMk v) ⟨v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩⟩

end TauCeti
