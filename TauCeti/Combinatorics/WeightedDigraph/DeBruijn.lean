/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.DeBruijn
public import TauCeti.Combinatorics.WeightedDigraph.MatrixTree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Combinatorics.WeightedDigraph.Balanced
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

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
(`TauCeti.DeBruijn.adjacency_pow_length`). So `B = A - (k / N) • J` satisfies `J * B = 0` and
`B ^ (n + 1) = A ^ n * B = 0`, and the Laplacian `k • 1 - A` plus `J` factors as
`(k • 1 - B) * (1 + (1 / k - 1 / N) • J)`. As `B` is nilpotent, the first factor has determinant
`k ^ N`, and the second has determinant `N / k` by the matrix determinant lemma. On the other
hand, the determinant of the Laplacian plus `J` is `N` times the sum of the arborescence sums over
all roots (`TauCeti.det_outLaplacian_add_const`), and these all agree, since the de Bruijn graph
is balanced. Hence `N ^ 2` times the arborescence sum is `N * k ^ (N - 1)`.

## References

* R. P. Stanley, *Topics in Algebraic Combinatorics*, author's draft of 1 February 2013,
  Chapter 10, Theorem 10.10, p. 197 (the reduced determinant for two letters, through the
  eigenvalues of the Laplacian), with Lemma 9.9, p. 177.
-/

public section

open Finset Matrix

namespace TauCeti.DeBruijn

section LinearAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A J : Matrix ι ι ℚ} {k N : ℚ}

/-- If `J * A = k • J`, `J * J = N • J` and `A ^ n = J`, then removing from `A` its component
`(k / N) • J` leaves a nilpotent matrix. -/
private theorem isNilpotent_sub_smul {n : ℕ} (hN : N ≠ 0) (hJA : J * A = k • J)
    (hJJ : J * J = N • J) (hpow : A ^ n = J) : IsNilpotent (A - (k / N) • J) := by
  have hJB : J * (A - (k / N) • J) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_smul, hJA, hJJ, smul_smul, div_mul_cancel₀ _ hN, sub_self]
  -- `B * B = A * B`, so `B ^ (m + 1) = A ^ m * B`, and `A ^ n * B = J * B = 0`.
  have hBB : (A - (k / N) • J) * (A - (k / N) • J) = A * (A - (k / N) • J) := by
    rw [Matrix.sub_mul _ _ (A - (k / N) • J), Matrix.smul_mul, hJB, smul_zero, sub_zero]
  have hpowB (m : ℕ) : (A - (k / N) • J) ^ (m + 1) = A ^ m * (A - (k / N) • J) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Matrix.mul_assoc, hBB, ← Matrix.mul_assoc, ← pow_succ]
  exact ⟨n + 1, by rw [hpowB, hpow, hJB]⟩

/-- If `A * J = J * A = k • J`, `J * J = N • J` and `A ^ n = J` for the all-ones matrix `J` on
`N` indices, with `k ≠ 0`, then `det (k • 1 - A + J) = N * k ^ (N - 1)`. -/
private theorem det_smul_one_sub_add_of_one {n : ℕ} (hk : k ≠ 0)
    (hN : (Fintype.card ι : ℚ) ≠ 0)
    (hAJ : A * of (fun _ _ ↦ 1) = k • of (fun _ _ ↦ 1))
    (hJA : of (fun _ _ ↦ 1) * A = k • of (fun _ _ ↦ 1)) (hpow : A ^ n = of fun _ _ ↦ 1) :
    (k • 1 - A + of fun _ _ ↦ 1).det = Fintype.card ι * k ^ (Fintype.card ι - 1) := by
  set N : ℚ := ((Fintype.card ι : ℕ) : ℚ)
  have hJJ : (of fun _ _ ↦ 1 : Matrix ι ι ℚ) * of (fun _ _ ↦ 1) = N • of fun _ _ ↦ 1 := by
    ext
    simp [Matrix.mul_apply, N]
  set B := A - (k / N) • of fun _ _ ↦ (1 : ℚ)
  -- Factor `k • 1 - A + J` through the nilpotent matrix `B`.
  have hfactor : k • 1 - A + of (fun _ _ ↦ 1) =
      (k • 1 - B) * (1 + vecMulVec ((1 / k - 1 / N) • fun _ ↦ 1) fun _ : ι ↦ 1) := by
    have hJ : vecMulVec ((1 / k - 1 / N) • fun _ : ι ↦ (1 : ℚ)) (fun _ : ι ↦ 1) =
        (1 / k - 1 / N) • of fun _ _ ↦ 1 := by
      ext
      simp [vecMulVec_apply]
    rw [hJ, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.sub_mul, Matrix.smul_mul, hAJ, hJJ]
    simp only [B, smul_smul, smul_sub]
    match_scalars <;> field_simp
    ring
  -- A nilpotent matrix has characteristic polynomial `X ^ N`.
  have hchar : B.charpoly = Polynomial.X ^ Fintype.card ι :=
    sub_eq_zero.mp <| isNilpotent_iff_eq_zero.mp <|
      isNilpotent_charpoly_sub_pow_of_isNilpotent (isNilpotent_sub_smul hN hJA hJJ hpow)
  have hdetB : (k • 1 - B).det = k ^ Fintype.card ι := by
    have := eval_charpoly B k
    rw [hchar, scalar_apply, ← smul_one_eq_diagonal] at this
    simpa using this.symm
  rw [hfactor, det_mul, hdetB, det_add_vecMulVec, adjugate_one, det_one, Matrix.one_mulVec]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_one, sum_const, card_univ, nsmul_eq_mul]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.cast_ne_zero.mp hN)
  simp only [N, hm, pow_succ, Nat.succ_sub_one] at hN ⊢
  field_simp
  ring

end LinearAlgebra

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
    (k := Fintype.card α) (by exact_mod_cast hα) (by simp [hcard, hα])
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
