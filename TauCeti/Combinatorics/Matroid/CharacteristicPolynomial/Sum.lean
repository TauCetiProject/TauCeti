/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Basic
public import TauCeti.Combinatorics.Matroid.Sum
import Mathlib.Data.ENat.BigOperators
import TauCeti.Combinatorics.Matroid.Rank.ENat

/-!
# The characteristic polynomial of a direct sum of matroids

The characteristic polynomial of the direct sum of finitely many matroids with disjoint finite
ground sets is the product of their characteristic polynomials
(`Matroid.characteristicPolynomial_disjointSigma`). A subset of the union of the ground sets is a
choice of a subset of each of them, and both its cardinality and its rank are sums over the
summands, so Whitney's expansion factors.

## References

* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, §7.7.1.
-/

public section

open Finset Polynomial
open scoped Function

namespace Matroid

variable {ι α : Type*} [Fintype ι]

/-- **The characteristic polynomial is multiplicative.** The characteristic polynomial of the
direct sum of finitely many finite matroids `M i` with disjoint ground sets is the product of the
characteristic polynomials of the `M i`. -/
theorem characteristicPolynomial_disjointSigma (M : ι → Matroid α) [∀ i, (M i).Finite]
    (h : Pairwise (Disjoint on fun i ↦ (M i).E)) :
    (Matroid.disjointSigma M h).characteristicPolynomial =
      ∏ i, (M i).characteristicPolynomial := by
  classical
  simp only [characteristicPolynomial_eq_sum]
  rw [prod_univ_sum]
  symm
  -- A subset of the ground set corresponds to the family of its intersections with the summands.
  have hinter {x : ι → Finset α}
      (hx : x ∈ Fintype.piFinset fun i ↦ (M i).ground_finite.toFinset.powerset) (i : ι) :
      univ.biUnion x ∩ (M i).ground_finite.toFinset = x i := by
    simp only [Fintype.mem_piFinset, mem_powerset] at hx
    ext e
    simp only [mem_inter, mem_biUnion, mem_univ, true_and, Set.Finite.mem_toFinset]
    refine ⟨fun ⟨⟨j, hj⟩, he⟩ ↦ ?_, fun he ↦ ⟨⟨i, he⟩, by simpa using hx i he⟩⟩
    by_cases hij : j = i
    · exact hij ▸ hj
    · exact (Set.disjoint_left.1 (h hij) (by simpa using hx j hj) he).elim
  refine sum_nbij' (fun x ↦ univ.biUnion x) (fun A i ↦ A ∩ (M i).ground_finite.toFinset)
    (fun x hx ↦ ?_) (fun A _ ↦ ?_) (fun x hx ↦ ?_) (fun A hA ↦ ?_) (fun x hx ↦ ?_)
  · simp only [Fintype.mem_piFinset, mem_powerset] at hx ⊢
    refine biUnion_subset.2 fun i _ e he ↦ ?_
    simpa using ⟨i, by simpa using hx i he⟩
  · simp [Fintype.mem_piFinset]
  · exact funext (hinter hx)
  · rw [mem_powerset] at hA
    ext e
    simpa using fun he ↦ by simpa using hA he
  · -- The cardinality and the rank of a union are the sums over the summands.
    have hx' (i : ι) : x i ⊆ (M i).ground_finite.toFinset :=
      mem_powerset.1 (Fintype.mem_piFinset.1 hx i)
    have hcard : #(univ.biUnion x) = ∑ i, #(x i) := card_biUnion fun i _ j _ hij ↦
      disjoint_left.2 fun e hi hj ↦ Set.disjoint_left.1 (h hij)
        (by simpa using hx' i hi) (by simpa using hx' j hj)
    have hrank (i : ι) : (M i).eRk (univ.biUnion x : Finset α) = (M i).eRk (x i) := by
      rw [← eRk_inter_ground, ← hinter hx i]
      simp
    have hfin (i : ι) (X : Set α) : (M i).eRk X ≠ ⊤ := ((M i).isRkFinite_set X).eRk_lt_top.ne
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, hcard, eRank_disjointSigma,
      eRk_disjointSigma, ENat.toNat_sum fun i _ ↦ (M i).eRank_ne_top_iff.2 inferInstance,
      ENat.toNat_sum fun i _ ↦ hfin i _, ← sum_tsub_distrib _ fun i _ ↦
        (M i).toNat_eRk_le_toNat_eRank _]
    simp only [hrank]

end Matroid
