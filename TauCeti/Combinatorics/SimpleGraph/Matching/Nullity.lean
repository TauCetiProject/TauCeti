/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Matching.Basic
public import TauCeti.Combinatorics.SimpleGraph.Matching.Polynomial
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.Matching.Forest

/-!
# The lowest term of the matching polynomial, and the nullity and determinant of a forest

The matching polynomial `μ(G) = Σ_k (-1)^k m_k t^(n - 2k)` of a graph on `n` vertices has lowest
term `t^(n - 2ν)`, where `ν` is the matching number: `m_ν ≠ 0`, since a maximum matching exists,
and `m_k = 0` for `k > ν`. For a forest the characteristic polynomial of the adjacency matrix is
the matching polynomial, so `0` is an adjacency eigenvalue of multiplicity `n - 2ν`, and the
determinant of the adjacency matrix is `(-1)^n μ(0) = (-1)^(n/2)` times the number of perfect
matchings, which is at most one.

## Main results

* `SimpleGraph.natTrailingDegree_matchingPolynomial`: the least power of `t` in `μ(G)` is
  `t^(n - 2ν)`, stated as `natTrailingDegree μ(G) + 2ν = n` in `ℕ∞`.
* `SimpleGraph.IsAcyclic.count_zero_adjSpectrum`: for a forest, `0` has multiplicity `n - 2ν` in
  the adjacency spectrum, stated as `count 0 + 2ν = n` in `ℕ∞`.
* `SimpleGraph.IsAcyclic.det_adjMatrix`: for a forest, `det A = (-1)^(n/2)` if it has a perfect
  matching and `det A = 0` otherwise, over every commutative ring.

## References

* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Springer 2014, Lemma 3.32, p. 42.

The trailing degree and the nullity are adapted from lean-ASGT,
<https://github.com/bjbraams/lean-ASGT>, file `ASGT/GraphPolynomials/Matching.lean`
(`natTrailingDegree_matchingPolynomial`, `IsAcyclic.count_zero_adjSpectrum`), where the matching
number is a natural number defined through finsets of edges.
-/

public section

open Polynomial

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- There is no matching with more edges than the matching number. -/
theorem matchingCount_eq_zero_of_matchingNum_lt (h : G.matchingNum < k) :
    G.matchingCount k = 0 := by
  have hempty : {M : G.Subgraph | M.IsMatching ∧ M.edgeSet.ncard = k} = ∅ :=
    Set.eq_empty_of_forall_notMem fun M ⟨hM, hk⟩ ↦
      (hk ▸ hM.ncard_edgeSet_le_matchingNum).not_gt h
  rw [matchingCount_def, hempty, Set.ncard_empty]

/-- On a finite vertex type there is a matching whose number of edges is the matching number. -/
theorem matchingCount_toNat_matchingNum_ne_zero [Finite V] :
    G.matchingCount G.matchingNum.toNat ≠ 0 := by
  obtain ⟨M, hM, he⟩ := G.matchingNum_exists matchingNum_ne_top_of_finite
  rw [matchingCount_def]
  exact Set.ncard_ne_zero_of_mem (a := M) ⟨hM, by rw [Set.ncard_def, he]⟩

/-- **The lowest term of the matching polynomial.** The least power of `t` occurring in the
matching polynomial of a graph on `n` vertices is `t^(n - 2ν)`, where `ν` is the matching number;
stated in `ℕ∞` without subtraction. -/
theorem natTrailingDegree_matchingPolynomial [Finite V] (G : SimpleGraph V) :
    (G.matchingPolynomial.natTrailingDegree : ℕ∞) + 2 * G.matchingNum = Nat.card V := by
  set ν := G.matchingNum.toNat
  have hν : G.matchingNum = ν := (ENat.natCast_toNat matchingNum_ne_top_of_finite).symm
  have h2ν : 2 * ν ≤ Nat.card V := by
    have h := G.two_mul_matchingNum_le_card
    rw [hν, ENat.card_eq_coe_natCard] at h
    exact_mod_cast h
  suffices G.matchingPolynomial.natTrailingDegree = Nat.card V - 2 * ν by
    rw [this, hν]
    norm_cast
    omega
  refine le_antisymm (natTrailingDegree_le_of_ne_zero ?_)
    (le_natTrailingDegree G.monic_matchingPolynomial.ne_zero fun j hj ↦ ?_)
  · rw [G.coeff_matchingPolynomial_card_sub_two_mul h2ν]
    simpa using matchingCount_toNat_matchingNum_ne_zero
  -- Below `t^(n - 2ν)` only the powers `t^(n - 2k)` with `k > ν` have the parity of `n`.
  rcases Nat.even_or_odd (Nat.card V + j) with ⟨m, hm⟩ | hodd
  · obtain ⟨k, hk, rfl⟩ : ∃ k, 2 * k ≤ Nat.card V ∧ j = Nat.card V - 2 * k :=
      ⟨(Nat.card V - j) / 2, by omega, by omega⟩
    have hνk : G.matchingNum < k := by
      rw [hν]
      exact_mod_cast (by omega : ν < k)
    rw [G.coeff_matchingPolynomial_card_sub_two_mul hk,
      matchingCount_eq_zero_of_matchingNum_lt hνk, Nat.cast_zero, mul_zero]
  · exact G.coeff_matchingPolynomial_eq_zero_of_odd hodd

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- **The nullity of a forest.** For a forest on `n` vertices with matching number `ν`, the
eigenvalue `0` has multiplicity `n - 2ν` in the adjacency spectrum; stated in `ℕ∞` without
subtraction. -/
theorem IsAcyclic.count_zero_adjSpectrum (hG : G.IsAcyclic) :
    (G.adjSpectrum.count 0 : ℕ∞) + 2 * G.matchingNum = Fintype.card V := by
  rw [G.adjSpectrum_eq_roots, hG.charpoly_adjMatrix_eq_matchingPolynomial, count_roots,
    ← map_zero (Int.castRingHom ℝ), ← eq_rootMultiplicity_map Int.cast_injective,
    rootMultiplicity_eq_natTrailingDegree', natTrailingDegree_matchingPolynomial,
    Nat.card_eq_fintype_card]

open Classical in
/-- **The determinant of a forest.** For a forest on `n` vertices, the determinant of the
adjacency matrix over any commutative ring is `(-1)^(n/2)` if the forest has a perfect matching,
and `0` otherwise. -/
theorem IsAcyclic.det_adjMatrix {R : Type*} [CommRing R] (hG : G.IsAcyclic) :
    (G.adjMatrix R).det =
      if ∃ M : G.Subgraph, M.IsPerfectMatching then (-1) ^ (Fintype.card V / 2) else 0 := by
  -- Over `ℤ`: `det A = (-1)^n χ(0)` and `χ = μ`, whose constant term counts perfect matchings.
  have hZ : (G.adjMatrix ℤ).det =
      if ∃ M : G.Subgraph, M.IsPerfectMatching then (-1) ^ (Fintype.card V / 2) else 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hG.charpoly_adjMatrix_eq_matchingPolynomial,
      coeff_zero_matchingPolynomial, Nat.card_eq_fintype_card]
    split_ifs with h
    · obtain ⟨M, hM⟩ := h
      have h1 : {M : G.Subgraph | M.IsPerfectMatching}.ncard = 1 := Set.ncard_eq_one.2
        ⟨M, Set.eq_singleton_iff_unique_mem.2 ⟨hM, fun N hN ↦ hG.eq_of_isPerfectMatching hN hM⟩⟩
      rw [h1, hM.even_card.neg_one_pow, Nat.cast_one, mul_one, one_mul]
    · have h0 : {M : G.Subgraph | M.IsPerfectMatching} = ∅ :=
        Set.eq_empty_of_forall_notMem fun M hM ↦ h ⟨M, hM⟩
      rw [h0, Set.ncard_empty, Nat.cast_zero, mul_zero, mul_zero]
  rw [← G.adjMatrix_map (Int.castRingHom R), ← RingHom.mapMatrix_apply, ← RingHom.map_det, hZ]
  split_ifs <;> simp

end SimpleGraph
