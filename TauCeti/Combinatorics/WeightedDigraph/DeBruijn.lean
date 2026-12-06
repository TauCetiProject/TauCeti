/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.DeBruijn
public import TauCeti.Combinatorics.WeightedDigraph.MatrixTree
import TauCeti.Combinatorics.WeightedDigraph.Balanced
import TauCeti.LinearAlgebra.Matrix.Determinant.AllOnes

/-!
# Spanning arborescences of de Bruijn graphs

The de Bruijn multidigraph on the words of length `n` over a finite alphabet with `k` letters has
`k ^ n` vertices and one arrow out of every vertex for each letter. Weighting each pair of
vertices by the number of arrows between them, the arborescence sum at any root counts the
spanning arborescences converging to it, as sets of arrows. This file proves that there are
`k ^ (k ^ n - n - 1)` of them (`TauCeti.DeBruijn.arborescenceSum_adjacency`), and so, by the
directed matrix-tree theorem, that the out-degree Laplacian with the row and the column of any
vertex deleted has determinant `k ^ (k ^ n - n - 1)`
(`TauCeti.DeBruijn.det_submatrix_outLaplacian_adjacency`). Together with the BEST theorem this
count gives the number of de Bruijn sequences.

## Implementation notes

The proof is linear algebra over `ℚ`. Write `A` for the adjacency matrix, `J` for the all-ones
matrix and `N = k ^ n`. Every row and every column of `A` sums to `k`, and `A ^ n = J`
(`TauCeti.DeBruijn.adjacency_pow_length`). So `B = A - (k / N) • J` is nilpotent
(`Matrix.isNilpotent_sub_div_smul`), and the Laplacian `k • 1 - A` plus `J` factors as
`(k • 1 - B) * (1 + (1 / k - 1 / N) • J)`. The first factor has determinant `k ^ N`, and the
second has determinant `N / k` by the matrix determinant lemma, so the Laplacian plus `J` has
determinant `N * k ^ (N - 1)` (`Matrix.det_smul_one_sub_add_of_one`). On the other hand, the
determinant of the Laplacian plus `J` is `N` times the sum of the arborescence sums over all
roots (`TauCeti.det_outLaplacian_add_const`), and these all agree, since the de Bruijn graph is
balanced. Hence `N ^ 2` times the arborescence sum is `N * k ^ (N - 1)`.

## References

* R. P. Stanley, *Topics in Algebraic Combinatorics*, author's draft of 1 February 2013,
  Chapter 10, Theorem 10.10, p. 197 (the reduced determinant for two letters, through the
  eigenvalues of the Laplacian), with Lemma 9.9, p. 177.
-/

public section

open Finset Matrix

namespace TauCeti.DeBruijn

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-- `N * τ = k ^ (N - 1)` for the de Bruijn graph on `N = k ^ n` words over `k ≠ 0` letters. -/
private theorem card_pow_mul_arborescenceSum_adjacency (hα : Fintype.card α ≠ 0)
    (r : Fin n → α) :
    Fintype.card α ^ n * arborescenceSum (fun u v ↦ adjacency (α := α) n u v) r =
      Fintype.card α ^ (Fintype.card α ^ n - 1) := by
  have hcard : Fintype.card (Fin n → α) = Fintype.card α ^ n := by simp
  have : Nonempty (Fin n → α) := ⟨r⟩
  set w : (Fin n → α) → (Fin n → α) → ℚ := fun u v ↦ adjacency n u v
  have hL :
      outLaplacian w = (Fintype.card α : ℚ) • 1 - (adjacency n).map (Nat.cast : ℕ → ℚ) := by
    rw [outLaplacian_def, smul_one_eq_diagonal]
    congr 1
    simp [w, ← Nat.cast_sum]
  have hdet := det_smul_one_sub_add_of_one (n := n) (A := (adjacency (α := α) n).map Nat.cast)
    (k := (Fintype.card α : ℚ)) (by exact_mod_cast hα) (by simp [hcard, hα])
    (by ext; simp [Matrix.mul_apply, ← Nat.cast_sum])
    (by ext; simp [Matrix.mul_apply, ← Nat.cast_sum])
    (by rw [← Nat.coe_castRingHom, ← Matrix.map_pow, adjacency_pow_length]; ext; simp)
  -- The de Bruijn graph is balanced, so all the arborescence sums agree.
  have hbal : ∀ v, ∑ u, w v u = ∑ u, w u v := by simp [w, ← Nat.cast_sum]
  have hτ : ((arborescenceSum (fun u v ↦ adjacency (α := α) n u v) r : ℕ) : ℚ) =
      arborescenceSum w r := by
    simpa using map_arborescenceSum (Nat.castRingHom ℚ) (fun u v ↦ adjacency (α := α) n u v) r
  rw [← hL, det_outLaplacian_add_const, one_mul,
    sum_congr rfl fun s _ ↦ arborescenceSum_eq_of_sum_eq_sum hbal s r, sum_const, card_univ,
    nsmul_eq_mul, ← hτ, hcard] at hdet
  have hN : ((Fintype.card α ^ n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero n hα
  exact_mod_cast mul_left_cancel₀ hN hdet

/-- **Spanning arborescences of the de Bruijn graph.** On the words of length `n` over an alphabet
with `k` letters, weighting each pair of words by the number of arrows of the de Bruijn graph
between them, the arborescence sum at every root is `k ^ (k ^ n - n - 1)`: this is the number of
spanning arborescences of the de Bruijn graph converging to any vertex. -/
theorem arborescenceSum_adjacency (r : Fin n → α) :
    arborescenceSum (fun u v ↦ adjacency (α := α) n u v) r =
      Fintype.card α ^ (Fintype.card α ^ n - n - 1) := by
  rcases subsingleton_or_nontrivial (Fin n → α) with hV | hV
  · -- With at most one vertex both sides are `1`.
    have h1 : Fintype.card α ^ n ≤ 1 := by
      simpa using Fintype.card_le_one_iff_subsingleton.mpr hV
    rw [arborescenceSum_of_subsingleton, Nat.sub_sub, Nat.sub_eq_zero_of_le (by omega), pow_zero]
  · have h1 : 1 < Fintype.card α ^ n := by
      simpa using Fintype.one_lt_card_iff_nontrivial.mpr hV
    have hn : n ≠ 0 := by
      rintro rfl
      simp at h1
    have hk : 1 < Fintype.card α := (Nat.one_lt_pow_iff hn).mp h1
    have hle : n < Fintype.card α ^ n := Nat.lt_pow_self hk
    have h := card_pow_mul_arborescenceSum_adjacency (by omega) r
    rw [show Fintype.card α ^ n - 1 = n + (Fintype.card α ^ n - n - 1) by omega, pow_add] at h
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h

/-- **The reduced Laplacian of the de Bruijn graph.** Over a commutative ring, the out-degree
Laplacian of the de Bruijn graph on the words of length `n` over `k` letters, with the row and the
column of any vertex deleted, has determinant `k ^ (k ^ n - n - 1)`. -/
theorem det_submatrix_outLaplacian_adjacency {R : Type*} [CommRing R] (r : Fin n → α) :
    ((outLaplacian fun u v ↦ (adjacency (α := α) n u v : R)).submatrix
      ((↑) : {v // v ≠ r} → Fin n → α) (↑)).det =
      (Fintype.card α : R) ^ (Fintype.card α ^ n - n - 1) := by
  have := map_arborescenceSum (Nat.castRingHom R) (fun u v ↦ adjacency (α := α) n u v) r
  rw [arborescenceSum_adjacency] at this
  rw [det_submatrix_outLaplacian]
  simpa using this.symm

end TauCeti.DeBruijn
