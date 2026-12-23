/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

import Mathlib.Data.Int.Order.Units

/-!
# Signed adjacency matrices

A *signing* of a simple graph `G` is a function `s : G.edgeSet → ℤˣ` assigning a sign `±1` to
every edge. Its signed adjacency matrix `G.signedAdjMatrix s` has the sign of the edge `ij` at
`(i, j)` when `i` and `j` are adjacent, and `0` otherwise. It is symmetric, the all-`1` signing
gives the adjacency matrix, and signings multiply entrywise: `s ↦ G.signedAdjMatrix s` takes the
pointwise product of signings to the Hadamard product of matrices, and the Hadamard square of
every signed adjacency matrix is the adjacency matrix.

A signing determines a 2-lift of `G`, whose spectrum is that of the adjacency matrix together with
that of the signed adjacency matrix, and averaging the characteristic polynomials of the signed
adjacency matrices over all signings gives the matching polynomial
(`SimpleGraph.sum_charpoly_signedAdjMatrix`).

Switching a signing at a vertex `v` negates the signs of the edges at `v` and keeps the others;
switching twice at the same vertex gives back the signing.

`SimpleGraph.switchSigning` is adapted from B. Braams, `lean-ASGT`
(https://github.com/bjbraams/lean-ASGT), `ASGT/ExpanderGraphs/Lifts.lean`.

## Main definitions

* `SimpleGraph.signedAdjMatrix G s`: the signed adjacency matrix of a signing `s` of `G`.
* `SimpleGraph.switchSigning G s v`: the signing `s` switched at the vertex `v`.

## Main results

* `SimpleGraph.isSymm_signedAdjMatrix`: signed adjacency matrices are symmetric.
* `SimpleGraph.signedAdjMatrix_one`: the all-`1` signing gives the adjacency matrix.
* `SimpleGraph.signedAdjMatrix_mul`, `SimpleGraph.signedAdjMatrix_hadamard_self`: the product of
  two signings gives the Hadamard product, and the Hadamard square is the adjacency matrix.
* `SimpleGraph.switchSigning_apply_of_mem`, `SimpleGraph.switchSigning_apply_of_notMem`: the
  signs of the edges at `v` are negated, the others kept; `SimpleGraph.switchSigning_switchSigning`:
  switching twice at the same vertex is the identity.
* `SimpleGraph.signedAdjMatrix_switchSigning_apply`, `SimpleGraph.signedAdjMatrix_switchSigning`:
  switching at `v` conjugates the signed adjacency matrix by the diagonal `±1` matrix that is
  `-1` exactly at `v`.

## References

* Y. Bilu, N. Linial, *Lifts, discrepancy and nearly optimal spectral gap*, Combinatorica 26
  (2006), §2.
* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families I: bipartite Ramanujan
  graphs of all degrees*, Ann. of Math. 182 (2015), §3.
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The signed adjacency matrix of a signing `s : G.edgeSet → ℤˣ` of the edges of `G`: its entry
at `(i, j)` is the sign `s` of the edge `ij` when `i` and `j` are adjacent, and `0` otherwise. -/
def signedAdjMatrix (s : G.edgeSet → ℤˣ) : Matrix V V ℤ :=
  Matrix.of fun i j =>
    if h : G.Adj i j then ((s ⟨s(i, j), G.mem_edgeSet.2 h⟩ : ℤˣ) : ℤ) else 0

variable {G} (s t : G.edgeSet → ℤˣ)

theorem signedAdjMatrix_apply (i j : V) :
    G.signedAdjMatrix s i j =
      if h : G.Adj i j then ((s ⟨s(i, j), G.mem_edgeSet.2 h⟩ : ℤˣ) : ℤ) else 0 := by
  rw [signedAdjMatrix, of_apply]

@[simp]
theorem signedAdjMatrix_apply_of_adj {i j : V} (h : G.Adj i j) :
    G.signedAdjMatrix s i j = ((s ⟨s(i, j), G.mem_edgeSet.2 h⟩ : ℤˣ) : ℤ) := by
  simp [signedAdjMatrix_apply, h]

@[simp]
theorem signedAdjMatrix_apply_of_not_adj {i j : V} (h : ¬G.Adj i j) :
    G.signedAdjMatrix s i j = 0 := by
  simp [signedAdjMatrix_apply, h]

theorem signedAdjMatrix_apply_self (i : V) : G.signedAdjMatrix s i i = 0 :=
  signedAdjMatrix_apply_of_not_adj s (G.loopless.irrefl i)

/-- An entry of a signed adjacency matrix vanishes exactly off the edges. -/
theorem signedAdjMatrix_apply_eq_zero_iff {i j : V} : G.signedAdjMatrix s i j = 0 ↔ ¬G.Adj i j :=
  ⟨fun h hadj ↦ (s ⟨s(i, j), G.mem_edgeSet.2 hadj⟩).ne_zero <| by
    rwa [signedAdjMatrix_apply_of_adj s hadj] at h, signedAdjMatrix_apply_of_not_adj s⟩

@[simp]
theorem transpose_signedAdjMatrix : (G.signedAdjMatrix s)ᵀ = G.signedAdjMatrix s := by
  ext i j
  rw [transpose_apply]
  by_cases h : G.Adj i j
  · simp_rw [signedAdjMatrix_apply_of_adj s h, signedAdjMatrix_apply_of_adj s h.symm,
      Sym2.eq_swap]
  · rw [signedAdjMatrix_apply_of_not_adj s h,
      signedAdjMatrix_apply_of_not_adj s fun h' ↦ h h'.symm]

/-- Signed adjacency matrices are symmetric. -/
@[simp]
theorem isSymm_signedAdjMatrix : (G.signedAdjMatrix s).IsSymm :=
  transpose_signedAdjMatrix s

/-- The all-`1` signing gives the adjacency matrix. -/
@[simp]
theorem signedAdjMatrix_one : G.signedAdjMatrix 1 = G.adjMatrix ℤ := by
  ext i j
  by_cases h : G.Adj i j <;> simp [h]

/-- Reversing every sign negates the signed adjacency matrix. -/
@[simp]
theorem signedAdjMatrix_neg : G.signedAdjMatrix (-s) = -G.signedAdjMatrix s := by
  ext i j
  by_cases h : G.Adj i j <;> simp [h]

/-- The pointwise product of two signings gives the Hadamard product of their signed adjacency
matrices. -/
theorem signedAdjMatrix_mul :
    G.signedAdjMatrix (s * t) = G.signedAdjMatrix s ⊙ G.signedAdjMatrix t := by
  ext i j
  by_cases h : G.Adj i j <;> simp [h]

/-- The Hadamard square of a signed adjacency matrix is the adjacency matrix: every entry of a
signed adjacency matrix squares to the corresponding entry of the adjacency matrix. -/
@[simp]
theorem signedAdjMatrix_hadamard_self :
    G.signedAdjMatrix s ⊙ G.signedAdjMatrix s = G.adjMatrix ℤ := by
  rw [← signedAdjMatrix_mul, show s * s = 1 from funext fun e ↦ Int.units_mul_self (s e),
    signedAdjMatrix_one]

end SimpleGraph

/-! ### Switching a signing at a vertex -/

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- Switching a signing `s` of `G` at the vertex `v` negates the signs of the edges at `v` and
keeps the signs of the other edges. -/
def switchSigning (s : G.edgeSet → ℤˣ) (v : V) : G.edgeSet → ℤˣ :=
  fun e ↦ if v ∈ (e : Sym2 V) then -s e else s e

variable {G}

/-- The sign of an edge after switching at `v`: negated if the edge contains `v`, unchanged
otherwise. -/
theorem switchSigning_apply (s : G.edgeSet → ℤˣ) (v : V) (e : G.edgeSet) :
    G.switchSigning s v e = if v ∈ (e : Sym2 V) then -s e else s e := (rfl)

/-- Switching at `v` negates the sign of an edge at `v`. -/
@[simp]
theorem switchSigning_apply_of_mem {s : G.edgeSet → ℤˣ} {v : V} {e : G.edgeSet}
    (h : v ∈ (e : Sym2 V)) : G.switchSigning s v e = -s e := by
  simp [switchSigning_apply, h]

/-- Switching at `v` keeps the sign of an edge not containing `v`. -/
@[simp]
theorem switchSigning_apply_of_notMem {s : G.edgeSet → ℤˣ} {v : V} {e : G.edgeSet}
    (h : v ∉ (e : Sym2 V)) : G.switchSigning s v e = s e := by
  simp [switchSigning_apply, h]

/-- Switching at `v` keeps the sign of an edge exactly when the edge does not contain `v`. -/
@[simp]
theorem switchSigning_apply_eq_self_iff {s : G.edgeSet → ℤˣ} {v : V} {e : G.edgeSet} :
    G.switchSigning s v e = s e ↔ v ∉ (e : Sym2 V) := by
  by_cases h : v ∈ (e : Sym2 V) <;> simp [h]

/-- Switching at `v` negates the sign of an edge exactly when the edge contains `v`. -/
@[simp]
theorem switchSigning_apply_eq_neg_iff {s : G.edgeSet → ℤˣ} {v : V} {e : G.edgeSet} :
    G.switchSigning s v e = -s e ↔ v ∈ (e : Sym2 V) := by
  by_cases h : v ∈ (e : Sym2 V) <;> simp [h]

/-- Switching twice at the same vertex gives back the original signing. -/
@[simp]
theorem switchSigning_switchSigning (s : G.edgeSet → ℤˣ) (v : V) :
    G.switchSigning (G.switchSigning s v) v = s := by
  funext e
  by_cases h : v ∈ (e : Sym2 V) <;> simp [h]

variable [DecidableRel G.Adj]

/-- Switching at `v` negates the entries of the signed adjacency matrix in the row and in the
column of `v`: the entry `(i, j)` is multiplied by `-1` for each of `i`, `j` equal to `v`. -/
@[simp]
theorem signedAdjMatrix_switchSigning_apply (s : G.edgeSet → ℤˣ) (v i j : V) :
    G.signedAdjMatrix (G.switchSigning s v) i j =
      (if i = v then -1 else 1) * (if j = v then -1 else 1) * G.signedAdjMatrix s i j := by
  by_cases h : G.Adj i j
  · simp only [signedAdjMatrix_apply_of_adj _ h, switchSigning_apply, Sym2.mem_iff]
    by_cases hi : i = v <;> by_cases hj : j = v
    · exact absurd (hi.trans hj.symm) h.ne
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj, Ne.symm hi, Ne.symm hj]
  · simp [h]

/-- Switching at `v` conjugates the signed adjacency matrix by the diagonal matrix with entry
`-1` at `v` and `1` elsewhere. -/
theorem signedAdjMatrix_switchSigning [Fintype V] (s : G.edgeSet → ℤˣ) (v : V) :
    G.signedAdjMatrix (G.switchSigning s v) =
      diagonal (fun i ↦ if i = v then -1 else 1) * G.signedAdjMatrix s *
        diagonal (fun i ↦ if i = v then -1 else 1) := by
  ext i j
  rw [signedAdjMatrix_switchSigning_apply, mul_diagonal, diagonal_mul, mul_right_comm]

end SimpleGraph
