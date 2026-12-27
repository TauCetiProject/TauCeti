/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.HyperplaneArrangement.Whitney
import TauCeti.Data.Finset.Basic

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

/-- **Deletion of a repeated hyperplane.** If some index `i ≠ i₀` has the same hyperplane as `i₀`,
then deleting `i₀` does not change the characteristic polynomial: `χ_A = χ_(A ∖ i₀)`. -/
theorem charPoly_delete_of_hyperplane_eq [Finite ι] {i₀ i : ι} (hi : i ≠ i₀)
    (h : A.hyperplane i = A.hyperplane i₀) : (A.delete i₀).charPoly = A.charPoly := by
  classical
  have := Fintype.ofFinite ι
  rw [charPoly_delete_eq_sum, charPoly_eq_sum, ← sum_filter_add_sum_filter_not
    (univ.filter fun B ↦ (A.flat B).Nonempty) (fun B ↦ i₀ ∉ B), filter_filter, filter_filter,
    left_eq_add, sum_filter]
  -- Adding `i` to a set containing `i₀` keeps its flat, so the sets `B ∌ i` and `insert i B`
  -- cancel in pairs.
  let F (B : Finset ι) : ℤ[X] :=
    if (A.flat B).Nonempty ∧ i₀ ∈ B then Polynomial.X ^ Module.finrank K (vectorSpan K (A.flat B))
    else 0
  have hF := sum_powerset_neg_one_pow_mul_eq_zero univ (fun j B ↦ if j = i then F B else 0)
    (fun _ _ ↦ 0) fun j _ t _ ↦ ?_
  · simp only [sum_ite_eq', mem_univ, ↓reduceIte, sum_const_zero, add_zero, powerset_univ] at hF
    exact (sum_congr rfl fun B _ ↦ by simp only [F, not_not, mul_ite, mul_zero]).trans hF
  · split_ifs with hj
    · subst hj
      by_cases h₀ : i₀ ∈ t
      · simp only [F, add_zero]
        rw [A.flat_insert_of_subset (h ▸ subset_flat_iff.1 le_rfl i₀ h₀)]
        simp [h₀]
      · simp [F, h₀, hi.symm]
    · simp

end TauCeti.Arrangement
