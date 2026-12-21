/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Combinatorics.Matroid.Flat.Lattice
import TauCeti.Data.Finset.Basic

/-!
# The Möbius function of the lattice of flats

For a finite loopless matroid, `Matroid.Flat.mu_bot_eq_sum` expresses `μ(⊥, F)` over any ring
as the sum of `(-1)^|A|` over ground subsets `A` with closure `F`. Summing over all flats below
or equal to `G` gives the alternating sum over the subsets of `G`, which vanishes unless
`G` is the empty flat. This identity gives the weights in the expansion of the characteristic
polynomial over flats.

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
  symm
  refine (IncidenceAlgebra.moebius_inversion_bot
    (fun G ↦ ∑ A ∈ M.ground_finite.toFinset.powerset with Flat.closure M (A : Finset α) = G,
      (-1 : R) ^ #A) (fun G ↦ if G = ⊥ then 1 else 0) ?_ F).trans ?_
  · intro G
    rw [sum_fiberwise_eq_sum_filter _ _ (fun A : Finset α ↦ Flat.closure M A)]
    symm
    -- The subsets with closure below G are exactly the subsets of G.
    trans ∑ A ∈ (M.set_finite G G.coe_subset_ground).toFinset.powerset, (-1 : R) ^ #A
    · refine sum_congr ?_ fun _ _ ↦ rfl
      ext A
      simp only [mem_filter, mem_powerset, Set.Finite.subset_toFinset, mem_Iic]
      exact ⟨fun h ↦ (Flat.closure_le_iff h.1).mp h.2,
        fun h ↦ ⟨h.trans G.coe_subset_ground, Flat.closure_le_of_subset h⟩⟩
    -- The alternating sum detects the empty set, which is the bottom flat by looplessness.
    classical
    simp only [sum_powerset_neg_one_pow_card_of_ring, Set.Finite.toFinset_eq_empty,
      ← M.loops_eq_empty, ← Flat.coe_bot, SetLike.coe_set_eq]
  · simp [mul_ite]

end Matroid.Flat
