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
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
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

/-- For a bipartite graph the adjacency matrix and its negative have the same characteristic
polynomial over any commutative ring. -/
theorem IsBipartite.charpoly_neg_adjMatrix (h : G.IsBipartite) (R : Type*) [CommRing R] :
    (-(G.adjMatrix R)).charpoly = (G.adjMatrix R).charpoly := by
  obtain ⟨col⟩ := h
  let s : V → R := fun v ↦ if col v = 0 then 1 else -1
  let D := diagonal s
  have hD : D * D = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext v
    unfold s
    split <;> simp
  have hconj : D * G.adjMatrix R * D = -G.adjMatrix R := by
    ext u v
    rw [mul_diagonal, diagonal_mul]
    by_cases hadj : G.Adj u v
    · have hcolors := col.valid hadj
      have opposed : col u = 0 ↔ col v ≠ 0 := by
        have hne : (col u : ℕ) ≠ (col v : ℕ) := fun he ↦ hcolors (Fin.ext he)
        have hu := (col u).isLt
        have hv := (col v).isLt
        simp only [← Fin.val_eq_val, Fin.val_zero]
        omega
      by_cases hu : col u = 0
      · simp [s, adjMatrix_apply, hadj, hu, opposed.mp hu]
      · have hv : col v = 0 := by simpa using mt opposed.mpr hu
        simp [s, adjMatrix_apply, hadj, hu, hv]
    · simp [s, adjMatrix_apply, hadj]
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
  have hadd : (0 : R) = ((total + total : ℕ) : R) := calc
    0 = -(total : R) + total := (neg_add_cancel _).symm
    _ = (total : R) + total := congrArg (· + (total : R)) htrace
    _ = _ := (Nat.cast_add _ _).symm
  have hzero : total = 0 := by
    have := Nat.cast_eq_zero.mp hadd.symm
    omega
  have hpos : 0 < Fintype.card {p : G.Walk v v // p.length = w.length} :=
    Fintype.card_pos_iff.mpr ⟨⟨w, rfl⟩⟩
  have hle := single_le_sum (f := fun u ↦
    Fintype.card {p : G.Walk u u // p.length = w.length}) (fun u _ ↦ Nat.zero_le _) (mem_univ v)
  change _ ≤ total at hle
  omega

/-- A finite simple graph is bipartite if and only if opposite roots of its real adjacency
characteristic polynomial have equal multiplicity. -/
theorem isBipartite_iff_rootMultiplicity_neg :
    G.IsBipartite ↔ ∀ μ : ℝ,
      Polynomial.rootMultiplicity (-μ) (G.adjMatrix ℝ).charpoly =
        Polynomial.rootMultiplicity μ (G.adjMatrix ℝ).charpoly := by
  let A := G.adjMatrix ℝ
  have hroots : (-A).charpoly.roots = A.charpoly.roots.map (fun x ↦ -x) := by
    have hscalar : (-1 : ℝ[X]) ^ Fintype.card V = C ((-1 : ℝ) ^ Fintype.card V) := by simp
    rw [charpoly_neg, hscalar, roots_C_mul _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),
      roots_comp_neg_X]
  have hneg (μ : ℝ) :
      (-A).charpoly.roots.count (-μ) = A.charpoly.roots.count μ := by
    rw [hroots, Multiset.count_map_eq_count' _ _ neg_injective]
  rw [isBipartite_iff_charpoly_neg_adjMatrix ℝ]
  change (-A).charpoly = A.charpoly ↔ _
  constructor
  · intro h μ
    change rootMultiplicity (-μ) A.charpoly = rootMultiplicity μ A.charpoly
    simpa only [h, count_roots] using hneg μ
  · intro h
    have hm : (-A).charpoly.roots = A.charpoly.roots := by
      apply Multiset.ext.mpr
      intro μ
      have he := hneg (-μ)
      rw [neg_neg, count_roots, count_roots] at he
      simpa only [count_roots] using he.trans (h μ)
    have hA : A.IsHermitian := isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
    rw [hA.neg.splits_charpoly.eq_prod_roots_of_monic (charpoly_monic _),
      hA.splits_charpoly.eq_prod_roots_of_monic (charpoly_monic _), hm]

end SimpleGraph
