/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Chvatal
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Chvátal's condition on a sorted degree sequence

For a nondecreasing listing `d₁, …, dₙ`, Chvátal's condition tests `dᵢ ≤ i → n ≤ dₙ₋ᵢ + i`.
The counting and sorted formulations agree separately at each index, so the same index witnesses
failure in both. This lets one read off the precise obstruction from the degrees of Chvátal's
extremal graphs. The positions in `Fin n` are zero-based: the two entries are at `i - 1` and
`Fin.rev i`, respectively.

## References

* V. Chvátal, *On Hamilton's ideals*, Journal of Combinatorial Theory, Series B 12 (1972),
  163–168.
* R. Diestel, *Graph Theory*, sixth edition, Theorem 10.2.1.
-/

public section

open Finset

namespace TauCeti

variable {V : Type*} [Fintype V] {n i : ℕ} {d : V → ℕ} {e : V ≃ Fin n}

/-- In a nondecreasing listing of `d`, the counts witnessing failure at `i` say exactly that
entry `i` is at most `i` and entry `n - i` is less than `n - i`, counting from one. -/
theorem chvatalCondition_failure_iff_of_monotone (hd : Monotone (d ∘ e.symm))
    (hi : 1 ≤ i) (hin : i < n) :
    (i ≤ #{v | d v ≤ i} ∧ #{v | n ≤ d v + i} ≤ i) ↔
      d (e.symm ⟨i - 1, by omega⟩) ≤ i ∧ d (e.symm (Fin.rev ⟨i, hin⟩)) + i < n := by
  have hlo := Tuple.lt_card_le_iff_apply_le_of_monotone (j := ⟨i - 1, by omega⟩) (a := i) hd
  -- Count large entries from the right, using the reversed listing.
  have hrev : Antitone (fun j => d (e.symm (Fin.rev j)) + i) :=
    fun _ _ h => Nat.add_le_add_right (hd (Fin.rev_anti h)) i
  have hhi := Tuple.lt_card_ge_iff_apply_ge_of_antitone (j := ⟨i, hin⟩) (a := n) hrev
  have hl : #{j | (d ∘ e.symm) j ≤ i} = #{v | d v ≤ i} := card_equiv e.symm (by simp)
  have hh : #{j | n ≤ d (e.symm (Fin.rev j)) + i} = #{v | n ≤ d v + i} :=
    card_equiv (Fin.revPerm.trans e.symm) (by simp)
  rw [hl] at hlo
  rw [hh] at hhi
  dsimp only [Function.comp_apply] at hlo hhi
  omega

/-- **Chvátal's condition in sorted form.** For any nondecreasing listing of the values of `d`,
the counting condition is equivalent to `dᵢ ≤ i → dₙ₋ᵢ ≥ n - i` for `1 ≤ i` and `2 * i < n`. -/
theorem chvatalCondition_iff_of_monotone (hd : Monotone (d ∘ e.symm)) :
    ChvatalCondition d ↔ ∀ (i : ℕ) (_ : 1 ≤ i) (_ : 2 * i < n),
      d (e.symm ⟨i - 1, by omega⟩) ≤ i → n ≤ d (e.symm (Fin.rev ⟨i, by omega⟩)) + i := by
  rw [chvatalCondition_iff, Fintype.card_congr e, Fintype.card_fin]
  refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun hin => ?_
  have := chvatalCondition_failure_iff_of_monotone hd hi (by omega)
  omega

end TauCeti
