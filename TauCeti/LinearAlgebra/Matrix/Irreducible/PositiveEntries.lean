/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Combinatorics.SimpleGraph.Star
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Primitivity and irreducibility from the positions of the positive entries

The positive entries of a power of an entrywise nonnegative square matrix are determined by the
positions of the positive entries of the matrix (`Matrix.pow_apply_pos_congr`). Hence two such
matrices with the same positive entries are primitive together (`Matrix.isPrimitive_congr`). This
applies for instance to a weighted adjacency matrix and the adjacency matrix of the same graph.

Irreducibility can be read off the positive entries as well. An entrywise nonnegative matrix is
irreducible when its positive entries contain a directed cycle through all indices
(`Matrix.isIrreducible_of_forall_pos_add_one`), or, on at least two indices, both orientations of
every edge of a connected simple graph (`Matrix.isIrreducible_of_connected`). For a star graph this
asks for the arrows in both directions between one index and every other
(`Matrix.isIrreducible_of_forall_ne_pos`).
-/

public section

namespace Matrix

section Primitive

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [LinearOrder R]
  [IsStrictOrderedRing R] {A B : Matrix n n R}

/-- If two entrywise nonnegative matrices have the same positive entries, then so do their
powers. -/
theorem pow_apply_pos_congr (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (h : ∀ i j, 0 < A i j ↔ 0 < B i j) (k : ℕ) (i j : n) :
    0 < (A ^ k) i j ↔ 0 < (B ^ k) i j := by
  have hpos {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < a * b ↔ 0 < a ∧ 0 < b :=
    ⟨fun hab ↦ ⟨pos_of_mul_pos_left hab hb, pos_of_mul_pos_right hab ha⟩, fun h ↦ mul_pos h.1 h.2⟩
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_pos_iff_of_nonneg fun l _ ↦ mul_nonneg (pow_apply_nonneg hA k i l) (hA l j),
      Finset.sum_pos_iff_of_nonneg fun l _ ↦ mul_nonneg (pow_apply_nonneg hB k i l) (hB l j)]
    simp only [hpos (pow_apply_nonneg hA k i _) (hA _ j), hpos (pow_apply_nonneg hB k i _) (hB _ j),
      ih, h]

/-- Two entrywise nonnegative matrices with the same positive entries are primitive together. -/
theorem isPrimitive_congr (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (h : ∀ i j, 0 < A i j ↔ 0 < B i j) : A.IsPrimitive ↔ B.IsPrimitive := by
  simp only [isPrimitive_iff, hA, hB, pow_apply_pos_congr hA hB h, implies_true, true_and]

end Primitive

section Irreducible

variable {R : Type*} [Ring R] [LinearOrder R]

open Fin.CommRing in
/-- An entrywise nonnegative matrix indexed by `Fin m` with a positive entry from each index to the
cyclically next one is irreducible. -/
theorem isIrreducible_of_forall_pos_add_one {m : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin m) R}
    (hA : ∀ i j, 0 ≤ A i j) (h : ∀ i, 0 < A i (i + 1)) : A.IsIrreducible := by
  refine (isIrreducible_iff_forall_transGen hA).mpr fun i j ↦ ?_
  have key (k : ℕ) : Relation.TransGen (fun i j ↦ 0 < A i j) i (i + ((k + 1 : ℕ) : Fin m)) := by
    induction k with
    | zero => exact .single (by simpa using h i)
    | succ k ih => exact ih.tail (by rw [Nat.cast_succ (k + 1), ← add_assoc]; exact h _)
  have := key (j - i - 1).val
  rwa [Nat.cast_succ, Fin.cast_val_eq_self, sub_add_cancel, add_sub_cancel] at this

/-- An entrywise nonnegative matrix on at least two indices is irreducible if its entries at all
pairs of adjacent vertices of some connected simple graph are positive. -/
theorem isIrreducible_of_connected {n : Type*} [Nontrivial n] {A : Matrix n n R}
    {G : SimpleGraph n} (hA : ∀ i j, 0 ≤ A i j) (hG : G.Connected)
    (h : ∀ i j, G.Adj i j → 0 < A i j) : A.IsIrreducible :=
  (isIrreducible_iff_forall_transGen hA).mpr fun i j ↦
    Relation.TransGen.mono h _ _ (SimpleGraph.connected_iff_forall_transGen_adj.mp hG i j)

/-- An entrywise nonnegative matrix on at least two indices is irreducible if the entries in both
directions between one index `c` and every other index are positive. -/
theorem isIrreducible_of_forall_ne_pos {n : Type*} [Nontrivial n] {A : Matrix n n R}
    (hA : ∀ i j, 0 ≤ A i j) (c : n) (h : ∀ i, i ≠ c → 0 < A i c ∧ 0 < A c i) :
    A.IsIrreducible := by
  refine isIrreducible_of_connected hA (SimpleGraph.connected_starGraph c) fun a b hab ↦ ?_
  obtain ⟨hne, rfl | rfl⟩ := SimpleGraph.starGraph_adj.mp hab
  · exact (h b hne.symm).2
  · exact (h a hne).1

end Irreducible

end Matrix
