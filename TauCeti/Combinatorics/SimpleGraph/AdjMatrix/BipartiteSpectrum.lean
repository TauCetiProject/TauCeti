/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Bipartite graphs and symmetric spectra

Negating a bipartite graph's adjacency matrix preserves its characteristic polynomial over
any commutative ring. In characteristic zero the polynomial equality also detects
bipartiteness, since traces of odd powers count closed walks of odd length. Over the reals
this is equivalent to equality of the root multiplicities at opposite eigenvalues.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Proposition 3.4.1.
* Axiom Math, [`CFSG-applications`, `nonempty_coloring`](https://github.com/AxiomMath/CFSG-applications/blob/3e9c51c6670343c4a740818fa1027f5fe3252b7b/conditional/CFSGOutside/VanDamHaemers/Facts.lean#L85-L111).
  The converse uses the odd closed-walk argument from this special case, with traces deduced
  from equality of characteristic polynomials.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A diagonal matrix of signs `±1` squares to the identity. -/
theorem diagonal_mul_self_of_forall_eq_one_or_eq_neg_one {R : Type*} [Ring R] {ε : V → R}
    (hpm : ∀ v, ε v = 1 ∨ ε v = -1) : diagonal ε * diagonal ε = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext v
  rcases hpm v with hv | hv <;> simp [hv]

/-- A sign `ε` that changes along every edge makes `diagonal ε` anticommute with the adjacency
matrix. -/
theorem diagonal_mul_adjMatrix_of_forall_adj {R : Type*} [Ring R] {ε : V → R}
    (hε : ∀ ⦃v w⦄, G.Adj v w → ε v = -ε w) :
    diagonal ε * G.adjMatrix R = -(G.adjMatrix R * diagonal ε) := by
  ext u v
  rw [diagonal_mul, Matrix.neg_apply, mul_diagonal]
  by_cases hadj : G.Adj u v
  · simp [adjMatrix_apply, hadj, hε hadj]
  · simp [adjMatrix_apply, hadj]

/-- For a bipartite graph the adjacency matrix and its negative have the same characteristic
polynomial over any commutative ring. -/
theorem IsBipartite.charpoly_neg_adjMatrix (h : G.IsBipartite) (R : Type*) [CommRing R] :
    (-(G.adjMatrix R)).charpoly = (G.adjMatrix R).charpoly := by
  obtain ⟨ε, hε, hpm⟩ := h.exists_sign (R := R)
  have hD := diagonal_mul_self_of_forall_eq_one_or_eq_neg_one hpm
  have hconj : diagonal ε * G.adjMatrix R * diagonal ε = -G.adjMatrix R := by
    rw [diagonal_mul_adjMatrix_of_forall_adj hε, Matrix.neg_mul, mul_assoc, hD, mul_one]
  rw [← hconj, charpoly_mul_comm, ← mul_assoc, hD, one_mul]

/-- Over a characteristic-zero commutative ring, the adjacency matrix has the same
characteristic polynomial as its negative exactly for bipartite graphs. -/
theorem isBipartite_iff_charpoly_neg_adjMatrix (R : Type*) [CommRing R] [CharZero R] :
    G.IsBipartite ↔ (-(G.adjMatrix R)).charpoly = (G.adjMatrix R).charpoly := by
  refine ⟨(·.charpoly_neg_adjMatrix R), fun h ↦ ?_⟩
  rw [isBipartite_iff_forall_walk_even_length]
  intro v w
  by_contra heven
  have hodd := Nat.not_even_iff_odd.mp heven
  have htrace := trace_pow_eq_of_charpoly_eq h w.length
  rw [hodd.neg_pow, trace_neg, trace] at htrace
  simp only [Matrix.diag, adjMatrix_pow_apply_eq_card_walk, ← Nat.cast_sum] at htrace
  let total := ∑ u : V, Fintype.card {p : G.Walk u u // p.length = w.length}
  have hadd : ((total + total : ℕ) : R) = 0 := by
    rw [Nat.cast_add]
    exact neg_eq_iff_add_eq_zero.mp htrace
  have hzero := Nat.cast_eq_zero.mp hadd
  have hpos : 0 < Fintype.card {p : G.Walk v v // p.length = w.length} :=
    Fintype.card_pos_iff.mpr ⟨⟨w, rfl⟩⟩
  have hle : Fintype.card {p : G.Walk v v // p.length = w.length} ≤ total :=
    single_le_sum (f := fun u ↦ Fintype.card {p : G.Walk u u // p.length = w.length})
      (fun u _ ↦ Nat.zero_le _) (mem_univ v)
  omega

/-- A finite simple graph is bipartite if and only if opposite roots of its real adjacency
characteristic polynomial have equal multiplicity. -/
theorem isBipartite_iff_rootMultiplicity_neg :
    G.IsBipartite ↔ ∀ μ : ℝ,
      Polynomial.rootMultiplicity (-μ) (G.adjMatrix ℝ).charpoly =
        Polynomial.rootMultiplicity μ (G.adjMatrix ℝ).charpoly := by
  rw [isBipartite_iff_charpoly_neg_adjMatrix ℝ]
  exact charpoly_neg_eq_iff_rootMultiplicity_neg _
    (isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).splits_charpoly

end SimpleGraph
