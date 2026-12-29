/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LatticeGraph
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Data.Fintype.Pi

/-!
# Boundary pairs of an interval of `ℤ`

An interval `[a, b]` of the one-dimensional lattice `ℤ`, written as the box
`Fintype.piFinset fun _ : Fin 1 ↦ Finset.Icc a b` in `ℤ^1 = Fin 1 → ℤ`, has at most two
nearest-neighbour pairs with exactly one point in it, whatever its length: the pairs
`(a - 1, a)` and `(b, b + 1)`.

## Main results

* `TauCeti.latticeGraph_one_sum_card_neighborFinset_sdiff_le_two`: an interval of `ℤ` has at most
  two boundary pairs.
-/

public section

open Finset

namespace TauCeti

/-- An interval `[a, b]` of `ℤ` has at most two boundary pairs: summed over the points `i` of the
interval, the neighbours of `i` in the lattice outside the interval number at most two. -/
theorem latticeGraph_one_sum_card_neighborFinset_sdiff_le_two (a b : ℤ) :
    ∑ i ∈ Fintype.piFinset fun _ : Fin 1 ↦ Icc a b,
      #((latticeGraph 1).neighborFinset i \ Fintype.piFinset fun _ : Fin 1 ↦ Icc a b) ≤ 2 := by
  have key {i j : Fin 1 → ℤ} (hi : i ∈ Fintype.piFinset fun _ : Fin 1 ↦ Icc a b)
      (hj : j ∈ (latticeGraph 1).neighborFinset i \ Fintype.piFinset fun _ : Fin 1 ↦ Icc a b) :
      j 0 = a - 1 ∧ i 0 = a ∨ j 0 = b + 1 ∧ i 0 = b := by
    rw [mem_sdiff, SimpleGraph.mem_neighborFinset, latticeGraph_adj, Fin.sum_univ_one,
      abs_eq zero_le_one, Fintype.mem_piFinset_iff_of_unique, Fin.default_eq_zero, mem_Icc] at hj
    rw [Fintype.mem_piFinset_iff_of_unique, Fin.default_eq_zero, mem_Icc] at hi
    omega
  have hext {i j : Fin 1 → ℤ} (hij : i 0 = j 0) : i = j :=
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

end TauCeti
