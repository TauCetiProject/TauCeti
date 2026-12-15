/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Combinatorics.Digraph.DeBruijn.Basic

/-!
# The characteristic polynomial of a de Bruijn adjacency matrix

The adjacency matrix of the de Bruijn graph on length-`n` words over a nonempty
alphabet of size `k` has characteristic polynomial `X^(k^n - 1) * (X - k)`.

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

end TauCeti.DeBruijn
