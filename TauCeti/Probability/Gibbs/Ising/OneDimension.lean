/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Ising.Basic
import TauCeti.Data.Fintype.Pi
import TauCeti.Probability.Gibbs.Potential.Boundary

/-!
# Uniqueness of the Ising Gibbs measure in one dimension

The spins outside a finite volume `Λ ⊆ ℤ^d` enter the Ising energy in `Λ` only through the
nearest-neighbour pairs with exactly one site in `Λ`. So two configurations that agree on `Λ` have
energies that differ by at most `2 |β|` times the number of these boundary pairs
(`TauCeti.abs_hamiltonian_isingPotential_sub_le`, in every dimension).

In one dimension an interval has two boundary pairs, whatever its length. The energies therefore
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

variable {d : ℕ} {β h : ℝ}

/-- An interval of `ℤ` has at most two boundary pairs. -/
private theorem sum_card_neighborFinset_sdiff_le_two (a b : ℤ) :
    ∑ i ∈ Fintype.piFinset fun _ : Fin 1 ↦ Icc a b,
      #((latticeGraph 1).neighborFinset i \ Fintype.piFinset fun _ : Fin 1 ↦ Icc a b) ≤ 2 := by
  have key {i j : Site 1} (hi : i ∈ Fintype.piFinset fun _ : Fin 1 ↦ Icc a b)
      (hj : j ∈ (latticeGraph 1).neighborFinset i \ Fintype.piFinset fun _ : Fin 1 ↦ Icc a b) :
      j 0 = a - 1 ∧ i 0 = a ∨ j 0 = b + 1 ∧ i 0 = b := by
    rw [mem_sdiff, SimpleGraph.mem_neighborFinset, latticeGraph_adj, Fin.sum_univ_one,
      abs_eq zero_le_one, Fintype.mem_piFinset_iff_of_unique, Fin.default_eq_zero, mem_Icc] at hj
    rw [Fintype.mem_piFinset_iff_of_unique, Fin.default_eq_zero, mem_Icc] at hi
    omega
  have hext {i j : Site 1} (hij : i 0 = j 0) : i = j :=
    funext fun k ↦ by rwa [Subsingleton.elim k 0]
  rw [← card_sigma]
  refine (card_le_card_of_injOn (t := {a - 1, b + 1}) (fun p ↦ p.2 0) ?_ ?_).trans card_le_two
  · intro p hp
    rw [mem_coe, mem_sigma] at hp
    rw [mem_coe, mem_insert, mem_singleton]
    exact (key hp.1 hp.2).imp And.left And.left
  · rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl (hjl : j 0 = l 0)
    rw [mem_coe, mem_sigma] at hij hkl
    have hi := key (i := i) (j := j) hij.1 hij.2
    have hk := key (i := k) (j := l) hkl.1 hkl.2
    have hab : a ≤ i 0 ∧ i 0 ≤ b := by
      simpa only [Fintype.mem_piFinset_iff_of_unique, Fin.default_eq_zero, mem_Icc] using hij.1
    obtain rfl : i = k := hext (by omega)
    obtain rfl : j = l := hext hjl
    rfl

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
    exact_mod_cast sum_card_neighborFinset_sdiff_le_two (-(n : ℤ)) n

end TauCeti
