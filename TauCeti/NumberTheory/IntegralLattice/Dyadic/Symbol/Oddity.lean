/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.IntegralLattice.Dyadic.Symbol.Basic

/-!
# The total oddity of a dyadic symbol

The oddity appearing in the global oddity formula is the sum of the constituent oddities,
with an additional four for each constituent of odd scale exponent and negative sign.
This correction is essential: the sum of the constituent oddities alone need not be
preserved by sign walking.

`TauCeti.TwoAdicSymbol.totalOddity` computes this residue modulo eight from the finite
symbol. It agrees with the partial signed oddity at any sufficiently large odd index,
and is therefore invariant under oddity fusion and sign walking. These statements hold
for arbitrary symbols, without any realizability assumption.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*,
  Chapter 15, §7.7 (the oddity condition).
* D. Allcock, I. Gal and A. Mark, *The Conway–Sloane calculus for 2-adic lattices*,
  §3 (oddity and antisquares).
-/

public section

namespace TauCeti.TwoAdicSymbol

variable {S T : TwoAdicSymbol}

/-- The total oddity modulo eight: the sum of the constituent oddities with a correction
of four at every odd scale exponent whose sign is negative. This is the dyadic term in
the global oddity formula. -/
def totalOddity (S : TwoAdicSymbol) : ZMod 8 :=
  ∑ i ∈ S.ranks.support, (S.oddity i + if Odd i ∧ S.sign i = true then 4 else 0)

/-- The finite formula for the total oddity. -/
theorem totalOddity_def (S : TwoAdicSymbol) :
    S.totalOddity =
      ∑ i ∈ S.ranks.support, (S.oddity i + if Odd i ∧ S.sign i = true then 4 else 0) :=
  (rfl)

/-- The total oddity can be summed over any finite set containing the nonempty constituents. -/
theorem totalOddity_eq_sum_of_support_subset (S : TwoAdicSymbol) {s : Finset ℕ}
    (hs : S.ranks.support ⊆ s) :
    S.totalOddity = ∑ i ∈ s, (S.oddity i + if Odd i ∧ S.sign i = true then 4 else 0) := by
  rw [totalOddity_def]
  refine Finset.sum_subset hs fun i _ hi ↦ ?_
  have hI : i ∉ S.typeI := fun h ↦ hi (S.typeI_subset_support h)
  have hz := Finsupp.notMem_support_iff.mp hi
  simp [S.oddity_eq_zero_of_notMem_typeI i hI, S.sign_eq_false_of_ranks_eq_zero i hz]

/-- A symbol with a single possibly nonempty constituent has that constituent's corrected
oddity. This includes the symbol of rank zero. -/
theorem totalOddity_eq_of_ranks_eq_single (hS : S.ranks = Finsupp.single i n) :
    S.totalOddity = S.oddity i + if Odd i ∧ S.sign i = true then 4 else 0 := by
  have hs : S.ranks.support ⊆ {i} := by
    rw [hS]
    exact Finsupp.support_single_subset
  rw [S.totalOddity_eq_sum_of_support_subset hs, Finset.sum_singleton]

/-- The total oddity of an empty symbol is zero. -/
@[simp]
theorem totalOddity_eq_zero_of_ranks_eq_zero (hS : S.ranks = 0) : S.totalOddity = 0 := by
  simp [totalOddity_def, hS]

/-- At an odd index beyond all nonempty constituents, the partial signed oddity is the
total oddity. The parity of the endpoint is essential for the signs at odd scales. -/
theorem totalOddity_eq_partialSignedOddity (S : TwoAdicSymbol) {j : ℕ} (hj : Odd j)
    (hs : S.ranks.support ⊆ Finset.Iic j) :
    S.totalOddity = S.partialSignedOddity j := by
  rw [S.totalOddity_eq_sum_of_support_subset hs, partialSignedOddity_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hij : i ≤ j + 1 := (Finset.mem_Iic.mp hi).trans (Nat.le_succ j)
  have heven : Even (j + 1) := hj.add_one
  simp [Nat.odd_sub' hij, heven]

/-- Oddity fusion and sign walking preserve the total oddity. In particular this
quantity is independent of the Jordan splitting used to describe a dyadic lattice. -/
theorem totalOddity_eq_of_eqvGen_move (h : Relation.EqvGen Move S T) :
    S.totalOddity = T.totalOddity := by
  obtain ⟨hp, hinv⟩ := eqvGen_move_iff.mp h
  let j := 2 * S.ranks.support.sup id + 1
  have hj : Odd j := odd_two_mul_add_one _
  have hs : S.ranks.support ⊆ Finset.Iic j := by
    intro i hi
    have hb : i ≤ S.ranks.support.sup id := Finset.le_sup (f := id) hi
    exact Finset.mem_Iic.mpr (by dsimp [j]; omega)
  have hr : S.ranks = T.ranks := congrArg DyadicJordanProfile.ranks hp
  have ht : T.ranks.support ⊆ Finset.Iic j := hr ▸ hs
  have hnext : j + 1 ∉ S.typeI := fun hi ↦ by
    have := Finset.mem_Iic.mp (hs (S.typeI_subset_support hi))
    omega
  rw [S.totalOddity_eq_partialSignedOddity hj hs,
    T.totalOddity_eq_partialSignedOddity hj ht, hinv j hnext]

end TauCeti.TwoAdicSymbol
