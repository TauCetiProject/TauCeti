/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Tournament.Matrix
import TauCeti.LinearAlgebra.Matrix.Minor.Update
import TauCeti.Algebra.BigOperators.Finset.Complement

/-!
# Moon's complementary principal-minor convolution

Let `A` be the dominance matrix of a finite tournament, and let `Aₖ` replace column `k`
by ones. Over a commutative ring of characteristic two, summing
`Aₖ.principalMinor s * Aₖ.principalMinor sᶜ` over all `k` and all sets `s` containing a
fixed vertex gives one. This evaluates the determinant expression in Moon's proof that a
tournament has an odd number of spanning paths.

The identity `Digraph.IsTournament.sum_det_updateCol_eq_sum_proper_principalMinor`
applies to every principal submatrix. The resulting
sum over strict inclusions cancels under `(s, t) ↦ (tᶜ, sᶜ)`, except for `(∅, univ)`.

## References

* J. W. Moon, *Topics on Tournaments*, 1968, proof of Theorem 14, pp. 28–31.
-/

public section

open Finset Matrix

namespace Digraph.IsTournament

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] [CharP R 2]
    {T : Digraph V} [DecidableRel T.Adj]

/-- Moon's column-replacement reduction on a principal submatrix, indexed by the original
vertices and their subsets. -/
theorem sum_principalMinor_updateCol_eq_sum_ssubset (hT : T.IsTournament) (s : Finset V) :
    (∑ k ∈ s, ((T.adjMatrix R).updateCol k (fun _ => 1)).principalMinor s) =
      ∑ t : Finset V with t ⊂ s, (T.adjMatrix R).principalMinor t := by
  have h := (hT.induce (s : Set V)).sum_det_updateCol_eq_sum_proper_principalMinor (R := R)
  rw [adjMatrix_induce] at h
  have hleft : (∑ k ∈ s, ((T.adjMatrix R).updateCol k (fun _ => 1)).principalMinor s) =
      ∑ k : s, (((T.adjMatrix R).submatrix Subtype.val Subtype.val).updateCol k
        (fun _ => 1)).det := by
    rw [← sum_coe_sort s]
    exact sum_congr rfl fun k _ => principalMinor_updateCol_of_mem _ _ k.property _
  refine hleft.trans (h.trans ?_)
  let e : s ↪ V := Function.Embedding.subtype (· ∈ s)
  refine sum_nbij' (fun u => u.map e) (fun t => t.subtype (· ∈ s)) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    have hsub : u.map e ⊆ s := fun _ hx => property_of_mem_map_subtype u hx
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, ?_⟩
    intro heq
    apply hu
    apply eq_univ_of_forall
    intro x
    have hx : (x : V) ∈ u.map e := heq.symm ▸ x.property
    simpa [e] using hx
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    intro heq
    apply ht.ne
    ext x
    constructor
    · exact fun hx => ht.subset hx
    · intro hx
      have hmem : (⟨x, hx⟩ : s) ∈ t.subtype (· ∈ s) := heq ▸ mem_univ _
      simpa using hmem
  · intro u _
    ext x
    simp [e]
  · intro t ht
    exact subtype_map_of_mem fun _ hx => (mem_filter.1 ht).2.subset hx
  · intro u _
    exact principalMinor_submatrix _ e u

/-- **Moon's complementary principal-minor identity.** Replacing each column of a
tournament's dominance matrix by ones, the convolution of complementary minors over sets
containing a fixed vertex is one in characteristic two. -/
theorem sum_sum_principalMinor_updateCol_mul_compl_eq_one (hT : T.IsTournament) (v : V) :
    (∑ k, ∑ s : Finset V with v ∈ s,
      ((T.adjMatrix R).updateCol k (fun _ => 1)).principalMinor s *
        ((T.adjMatrix R).updateCol k (fun _ => 1)).principalMinor sᶜ) = 1 := by
  have : Nonempty V := ⟨v⟩
  let f : Finset V → R := (T.adjMatrix R).principalMinor
  let b : Finset V → R := fun s => (∑ t : Finset V with t ⊂ s, f t) * f sᶜ
  have hsplit (s : Finset V) :
      (∑ k, ((T.adjMatrix R).updateCol k (fun _ => 1)).principalMinor s *
        ((T.adjMatrix R).updateCol k (fun _ => 1)).principalMinor sᶜ) = b s + b sᶜ := by
    rw [sum_principalMinor_updateCol_mul_compl,
      hT.sum_principalMinor_updateCol_eq_sum_ssubset,
      hT.sum_principalMinor_updateCol_eq_sum_ssubset]
    simp only [b, f, compl_compl]
    rw [mul_comm ((T.adjMatrix R).principalMinor s)]
  have heval : (∑ s, b s) = 1 := by
    calc
      (∑ s, b s) = ∑ t : Finset V, ∑ s : Finset V with t ⊂ s, f t * f sᶜ := by
        simp only [b, sum_mul, sum_filter, ite_mul, zero_mul]
        rw [sum_comm]
      _ = f ∅ * f ∅ := sum_sum_ssubset_mul_compl f
      _ = 1 := by simp [f]
  have hcompl : (∑ s : Finset V with v ∈ s, b sᶜ) =
      ∑ s : Finset V with v ∉ s, b s := by
    refine sum_nbij' (fun s => sᶜ) (fun s => sᶜ) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simpa using hs
    · intro s hs
      simpa using hs
    · simp
    · simp
    · simp
  rw [sum_comm]
  simp_rw [hsplit]
  rw [sum_add_distrib, hcompl, sum_filter_add_sum_filter_not]
  exact heval

end Digraph.IsTournament
