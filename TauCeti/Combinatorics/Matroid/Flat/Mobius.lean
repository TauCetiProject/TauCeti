/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Combinatorics.Matroid.Flat.Lattice
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Crosscut

/-!
# The Möbius function of the lattice of flats

For a finite loopless matroid, `Matroid.Flat.mu_bot_eq_sum` expresses `μ(⊥, F)` over any ring
as the sum of `(-1)^|A|` over ground subsets `A` with closure `F`. This is the dual crosscut theorem
for the closures of the elements of the ground set, whose join over `A` is the closure of `A`; the
closures are not the bottom flat because there are no loops. The identity gives the weights in the
expansion of the characteristic polynomial over flats.

## References

* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, §7.7.1,
  for the subset and flat formulas for the matroid characteristic polynomial.
* R. P. Stanley, *An introduction to hyperplane arrangements*, equation (22), p. 34,
  for the Möbius weights in the flat formula.
-/

public section

open Finset

namespace Matroid.Flat

variable {α : Type*} {M : Matroid α} [M.Finite]

/-- In a finite loopless matroid, the Möbius value from the bottom flat to `F` is the
alternating sum over the ground subsets whose closure is `F`. -/
theorem mu_bot_eq_sum {R : Type*} [Ring R] [M.Loopless] [DecidableEq M.Flat] (F : M.Flat) :
    IncidenceAlgebra.mu R ⊥ F =
      ∑ A ∈ M.ground_finite.toFinset.powerset with Flat.closure M (A : Finset α) = F,
        (-1 : R) ^ #A := by
  rw [IncidenceAlgebra.mu_bot_eq_sum_crosscut_dual M.ground_finite.toFinset
    (fun e ↦ Flat.closure M {e}) (fun e he h ↦ ?_) fun G hG _ ↦ ?_]
  · -- The join of the closures of the elements of `A` is the closure of `A`.
    have hsup (A : Finset α) : (A.sup fun e ↦ Flat.closure M {e}) = Flat.closure M A := by
      have h := M.closure_biUnion_closure_eq_closure_biUnion (fun e ↦ {e}) (A : Set α)
      rw [Set.biUnion_of_singleton] at h
      refine SetLike.coe_injective ?_
      simpa [Finset.sup_eq_iSup, M.closure_iUnion_closure_eq_closure_iUnion] using h
    simp only [hsup]
  · have he : {e} ⊆ M.E := by simpa using he
    simpa [M.loops_eq_empty] using (closure_le_iff he).1 h.le
  · obtain ⟨e, he, -⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.2 hG)
    exact ⟨e, by simpa using G.coe_subset_ground he, closure_le_of_subset (by simpa using he)⟩

end Matroid.Flat
