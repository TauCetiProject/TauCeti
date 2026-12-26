/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.HyperplaneArrangement.Whitney

/-!
# Deleting a repeated hyperplane

Let `A` be a hyperplane arrangement and `i₀` an index. Whitney's formula
(`TauCeti.Arrangement.charPoly_eq_sum`) splits `χ_A` into the sum over the sets of indices without
`i₀`, which is `χ_(A ∖ i₀)` (`TauCeti.Arrangement.charPoly_delete_eq_sum`), and the sum over the
sets containing `i₀`. If some other index `i ≠ i₀` has the same hyperplane, adding or removing `i`
in a set containing `i₀` changes neither its flat nor whether it has a common point, and changes the
sign of its term, so the second sum vanishes: then `χ_A = χ_(A ∖ i₀)`
(`TauCeti.Arrangement.charPoly_delete_of_hyperplane_eq`). This is the case of a repeated hyperplane
in the deletion–restriction recursion; when `H_(i₀)` is not repeated, the second sum is `-χ` of the
restriction of `A` to `H_(i₀)`.

## References

* R. P. Stanley, *An introduction to hyperplane arrangements*, in *Geometric combinatorics*,
  IAS/Park City Math. Ser. 13, Amer. Math. Soc., 2007, Lemma 2.2 and its proof.
-/

public section

open Finset OrderDual Polynomial

namespace TauCeti.Arrangement

variable {K ι d : Type*} [Field K] [Fintype d] (A : Arrangement K ι d)

open Classical in
/-- The characteristic polynomial of the deletion `A ∖ i₀` is Whitney's sum for `A` restricted to
the sets of indices that do not contain `i₀`. -/
theorem charPoly_delete_eq_sum [Fintype ι] (i₀ : ι) :
    (A.delete i₀).charPoly = ∑ B ∈ (univ : Finset (Finset ι)) with
        (A.flat B).Nonempty ∧ i₀ ∉ B,
      (-1) ^ #B * Polynomial.X ^ Module.finrank K (vectorSpan K (A.flat B)) := by
  classical
  rw [charPoly_eq_sum]
  refine sum_nbij' (fun B ↦ B.map (Function.Embedding.subtype _))
    (fun B ↦ B.subtype (· ≠ i₀)) (fun B hB ↦ ?_) (fun B hB ↦ ?_) (fun B _ ↦ ?_) (fun B hB ↦ ?_)
    fun B _ ↦ ?_
  · simp only [mem_filter, mem_univ, true_and, flat_delete] at hB ⊢
    exact ⟨hB, by simp⟩
  · simp only [mem_filter, mem_univ, true_and, flat_delete] at hB ⊢
    rw [subtype_map_of_mem fun i hi ↦ ne_of_mem_of_not_mem hi hB.2]
    exact hB.1
  · exact map_injective _ (subtype_map_of_mem fun _ hi ↦ property_of_mem_map_subtype B hi)
  · simp only [mem_filter, mem_univ, true_and] at hB
    exact subtype_map_of_mem fun i hi ↦ ne_of_mem_of_not_mem hi hB.2
  · rw [flat_delete, card_map]

/-- If `H_i = H_(i₀)` and `i₀ ∈ B`, then adding or removing `i` does not change the flat of `B`. -/
private lemma flat_toggle_of_hyperplane_eq [DecidableEq ι] {i₀ i : ι} (hi : i ≠ i₀)
    (h : A.hyperplane i = A.hyperplane i₀) {B : Finset ι} (hB : i₀ ∈ B) :
    A.flat (if i ∈ B then B.erase i else insert i B) = A.flat B := by
  have key {C : Finset ι} (hC : i₀ ∈ C) : A.flat (insert i C) = A.flat C :=
    A.flat_insert_of_subset (h ▸ subset_flat_iff.1 le_rfl i₀ hC)
  split_ifs with hiB
  · conv_rhs => rw [← insert_erase hiB]
    exact (key (mem_erase.2 ⟨hi.symm, hB⟩)).symm
  · exact key hB

/-- **Deletion of a repeated hyperplane.** If some index `i ≠ i₀` has the same hyperplane as `i₀`,
then deleting `i₀` does not change the characteristic polynomial: `χ_A = χ_(A ∖ i₀)`. -/
theorem charPoly_delete_of_hyperplane_eq [Finite ι] {i₀ i : ι} (hi : i ≠ i₀)
    (h : A.hyperplane i = A.hyperplane i₀) : (A.delete i₀).charPoly = A.charPoly := by
  classical
  have := Fintype.ofFinite ι
  rw [charPoly_delete_eq_sum, charPoly_eq_sum, ← sum_filter_add_sum_filter_not
    (univ.filter fun B ↦ (A.flat B).Nonempty) (fun B ↦ i₀ ∉ B), filter_filter, filter_filter,
    left_eq_add]
  -- Toggling `i` is a sign-reversing involution on the sets with a common point containing `i₀`.
  refine sum_involution (fun B _ ↦ if i ∈ B then B.erase i else insert i B)
    (fun B hB ↦ ?_) (fun B _ _ ↦ ?_) (fun B hB ↦ ?_) fun B _ ↦ ?_
  · simp only [mem_filter, mem_univ, true_and, not_not] at hB
    rw [A.flat_toggle_of_hyperplane_eq hi h hB.2, ← add_mul]
    split_ifs with hiB
    · rw [← card_erase_add_one hiB, pow_succ]
      ring
    · rw [card_insert_of_notMem hiB, pow_succ]
      ring
  · split_ifs with hiB
    · exact fun he ↦ notMem_erase i B (by rwa [he])
    · exact fun he ↦ hiB (he ▸ mem_insert_self i B)
  · simp only [mem_filter, mem_univ, true_and, not_not] at hB ⊢
    refine ⟨A.flat_toggle_of_hyperplane_eq hi h hB.2 ▸ hB.1, ?_⟩
    split_ifs
    · exact mem_erase.2 ⟨hi.symm, hB.2⟩
    · exact mem_insert_of_mem hB.2
  · by_cases hiB : i ∈ B
    · simp [hiB, insert_erase hiB]
    · simp [hiB, erase_insert hiB]

end TauCeti.Arrangement
