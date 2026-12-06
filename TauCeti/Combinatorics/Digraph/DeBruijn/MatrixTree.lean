/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.DeBruijn.Basic
public import TauCeti.Combinatorics.WeightedDigraph.Balanced
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Derivative

/-!
# Spanning arborescences of de Bruijn graphs

The adjacency matrix of the de Bruijn graph on length-`n` words over a nonempty
alphabet of size `k` has characteristic polynomial `X^(k^n - 1) * (X - k)`.
Its reduced out-degree Laplacian consequently has determinant `k^(k^n - n - 1)`.
This is the spanning-arborescence factor in the BEST enumeration of de Bruijn sequences.

The calculation follows R. P. Stanley, *Topics in Algebraic Combinatorics*, draft of
1 February 2013, Theorem 10.10, p. 197, for an arbitrary finite alphabet. We compute
the characteristic polynomial by factoring successive adjacency matrices through the
prefix and suffix maps and using Mathlib's rectangular-matrix identity.
-/

public section

open Finset Matrix Polynomial

namespace TauCeti.DeBruijn

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

private theorem charpoly_adjacency_succ (R : Type*) [CommRing R] [Nonempty α] (n : ℕ) :
    ((adjacency (α := α) (n + 1)).map (Nat.castRingHom R)).charpoly =
      X ^ (Fintype.card α ^ (n + 1) - Fintype.card α ^ n) *
        ((adjacency (α := α) n).map (Nat.castRingHom R)).charpoly := by
  let S : Matrix (Fin (n + 1) → α) (Fin n → α) R :=
    fun u v ↦ if Fin.tail u = v then 1 else 0
  let P : Matrix (Fin n → α) (Fin (n + 1) → α) R :=
    fun u v ↦ if u = Fin.init v then 1 else 0
  have hSP : S * P = (adjacency (α := α) (n + 1)).map (Nat.castRingHom R) := by
    ext u v
    rw [Matrix.mul_apply]
    simp only [S, P, ite_mul, one_mul, zero_mul]
    simp [adjacency_succ]
  have hPS : P * S = (adjacency (α := α) n).map (Nat.castRingHom R) := by
    ext u v
    rw [Matrix.mul_apply, ← (Fin.snocEquiv fun _ : Fin (n + 1) ↦ α).sum_comp,
      Fintype.sum_prod_type]
    simp only [S, P, Fin.snocEquiv_apply, Fin.init_snoc, ite_mul, one_mul, zero_mul]
    simp only [Matrix.map_apply, adjacency_apply, map_sum]
    apply sum_congr rfl
    intro a _
    simp only [sum_ite_eq, mem_univ, ite_true]
    by_cases h : step u a = v <;>
      simp only [step_def] at h <;> simp [step_def, h]
  rw [← hSP, ← hPS]
  convert Matrix.charpoly_mul_comm_of_le S P ?_ using 1 <;>
    simp only [Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_right Fintype.card_pos (Nat.le_succ n)

/-- The characteristic polynomial of a de Bruijn adjacency matrix over any commutative
ring. The nonempty alphabet ensures that the graph has `k^n ≥ 1` vertices. -/
theorem charpoly_adjacency (R : Type*) [CommRing R] [Nonempty α] (n : ℕ) :
    ((adjacency (α := α) n).map (Nat.castRingHom R)).charpoly =
      X ^ (Fintype.card α ^ n - 1) * (X - C (Fintype.card α : R)) := by
  induction n with
  | zero =>
    simp [Matrix.charpoly, Matrix.charmatrix]
  | succ n ih =>
    rw [charpoly_adjacency_succ, ih, ← mul_assoc, ← pow_add]
    congr 2
    have hpos : 0 < Fintype.card α ^ n := pow_pos Fintype.card_pos _
    have hle : Fintype.card α ^ n ≤ Fintype.card α ^ (n + 1) :=
      Nat.pow_le_pow_right Fintype.card_pos (Nat.le_succ n)
    omega

private theorem card_mul_arborescenceSum_adjacency (R : Type*) [CommRing R] [Nonempty α]
    (r : Fin n → α) :
    (Fintype.card α ^ n : ℕ) *
        arborescenceSum (fun u v ↦ (adjacency n u v : R)) r =
      (Fintype.card α : R) ^ (Fintype.card α ^ n - 1) := by
  let A := (adjacency (α := α) n).map (Nat.castRingHom R)
  have heval : A.charmatrix.map (evalRingHom (Fintype.card α : R)) =
      outLaplacian (fun u v ↦ (adjacency n u v : R)) := by
    ext u v
    simp [A, charmatrix, outLaplacian_def, diagonal_apply, ← Nat.cast_sum, apply_ite]
  have hbal (u : Fin n → α) :
      ∑ v, (adjacency n u v : R) = ∑ v, (adjacency n v u : R) := by
    simp [← Nat.cast_sum]
  have h := congrArg (evalRingHom (Fintype.card α : R))
    (Matrix.derivative_charpoly_eq_trace_adjugate A)
  rw [AddMonoidHom.map_trace] at h
  have hadj := (evalRingHom (Fintype.card α : R)).map_adjugate A.charmatrix
  simp only [RingHom.mapMatrix_apply, heval] at hadj
  rw [hadj] at h
  have hchar : A.charpoly =
      X ^ (Fintype.card α ^ n - 1) * (X - C (Fintype.card α : R)) :=
    charpoly_adjacency R n
  rw [hchar] at h
  simpa [derivative_mul, Matrix.trace, adjugate_outLaplacian,
    (fun i ↦ arborescenceSum_eq_of_sum_eq_sum hbal i r), Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul] using h.symm

/-- The number of spanning arborescences converging to any specified de Bruijn vertex.
The formula also covers the empty register and a one-letter alphabet. -/
@[simp] theorem arborescenceSum_adjacency (r : Fin n → α) :
    arborescenceSum (adjacency n) r =
      Fintype.card α ^ (Fintype.card α ^ n - n - 1) := by
  cases n with
  | zero => simpa using arborescenceSum_of_subsingleton (adjacency 0) r
  | succ n =>
    have : Nonempty α := ⟨r 0⟩
    by_cases hk : Fintype.card α = 1
    · have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hk.le
      simpa [hk] using arborescenceSum_of_subsingleton (adjacency (n + 1)) r
    · have hk2 : 1 < Fintype.card α := by have := Fintype.card_pos (α := α); omega
      have hbound : n + 1 < Fintype.card α ^ (n + 1) := Nat.lt_pow_self hk2
      have h := card_mul_arborescenceSum_adjacency ℤ r
      have hcast : ((arborescenceSum (adjacency (n + 1)) r : ℕ) : ℤ) =
          arborescenceSum (fun u v ↦ (adjacency (n + 1) u v : ℤ)) r :=
        map_arborescenceSum (Nat.castRingHom ℤ) (adjacency (n + 1)) r
      rw [← hcast] at h
      have hnat : Fintype.card α ^ (n + 1) * arborescenceSum (adjacency (n + 1)) r =
          Fintype.card α ^ (Fintype.card α ^ (n + 1) - 1) := by exact_mod_cast h
      apply Nat.eq_of_mul_eq_mul_left (pow_pos (Fintype.card_pos (α := α)) (n + 1))
      rw [← pow_add]
      convert hnat using 1
      congr 1
      omega

/-- The reduced Laplacian determinant of a de Bruijn graph, over any commutative ring.
For words of length `n` and an alphabet of size `k`, its value is `k^(k^n - n - 1)`. -/
@[simp] theorem det_submatrix_outLaplacian_adjacency (R : Type*) [CommRing R]
    (r : Fin n → α) :
    ((outLaplacian (fun u v ↦ (adjacency n u v : R))).submatrix
      ((↑) : {v // v ≠ r} → (Fin n → α)) (↑)).det =
        (Fintype.card α : R) ^ (Fintype.card α ^ n - n - 1) := by
  rw [det_submatrix_outLaplacian]
  have h := map_arborescenceSum (Nat.castRingHom R) (adjacency n) r
  rw [arborescenceSum_adjacency] at h
  simpa using h.symm

end TauCeti.DeBruijn
