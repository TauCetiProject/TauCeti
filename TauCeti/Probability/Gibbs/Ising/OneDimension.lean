/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Ising.Basic
import TauCeti.Combinatorics.SimpleGraph.LatticeGraph.Interval
import TauCeti.Data.Fintype.Pi
import TauCeti.Probability.Gibbs.Potential.Boundary

/-!
# Uniqueness of the Ising Gibbs measure in one dimension

The spins outside a finite volume `Λ ⊆ ℤ^d` enter the Ising energy in `Λ` only through the
nearest-neighbour pairs with exactly one site in `Λ`. So two configurations that agree on `Λ` have
energies that differ by at most `2 |β|` times the number of these boundary pairs
(`TauCeti.abs_hamiltonian_isingPotential_sub_le`, in every dimension).

In one dimension an interval has two boundary pairs, whatever its length
(`TauCeti.latticeGraph_one_sum_card_neighborFinset_sdiff_le_two`). The energies therefore
differ by at most `4 |β|`, uniformly over the intervals, and the general uniqueness theorem for
bounded boundary interactions, `TauCeti.Potential.existsUnique_isGibbs_of_boundary_bounded`, gives
exactly one Gibbs measure: the one-dimensional Ising model has no phase transition at any inverse
temperature `β`, of either sign, and any field `h`.

## Main results

* `TauCeti.existsUnique_isIsingGibbs_one`: the one-dimensional Ising model has exactly one Gibbs
  measure.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Theorem 3.25, p. 110, and Corollary 6.41, p. 295.
-/

public section

open Finset

namespace TauCeti

/-- **Uniqueness in one dimension.** The one-dimensional Ising model has exactly one Gibbs
probability measure, at every real inverse temperature `β` and every field `h`. -/
theorem existsUnique_isIsingGibbs_one (β h : ℝ) : ∃! ν, IsIsingGibbs 1 β h ν := by
  simp only [isIsingGibbs_def]
  refine Potential.existsUnique_isGibbs_of_boundary_bounded _ (isAbsSummable_isingPotential 1 β h)
    (D := 2 * (2 * |β|)) fun s ↦ ?_
  let n := s.sup fun i ↦ (i 0).natAbs
  refine ⟨Fintype.piFinset fun _ ↦ Icc (-(n : ℤ)) n, fun i hi ↦ ?_, fun ω η hωη ↦ ?_⟩
  · have hle : (i 0).natAbs ≤ n := le_sup (f := fun i : Site 1 ↦ (i 0).natAbs) hi
    rw [Fintype.mem_piFinset_iff_of_unique, Fin.default_eq_zero, mem_Icc]
    omega
  · refine (abs_hamiltonian_isingPotential_sub_le hωη).trans ?_
    gcongr
    exact_mod_cast latticeGraph_one_sum_card_neighborFinset_sdiff_le_two (-(n : ℤ)) n

end TauCeti
