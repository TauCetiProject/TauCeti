/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.LinearAlgebra.Matrix.Circulant
import TauCeti.LinearAlgebra.Matrix.Determinant.OneAddCyclicShift
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

/-!
# Incidence matrices of bipartite graphs are totally unimodular

A simple graph `G`, on any vertex type, is bipartite exactly when its vertex-edge incidence
matrix `G.incMatrix ℤ` is totally unimodular. Together with the integrality of the vertices of
polyhedra cut out by totally unimodular matrices, this is what makes the matching polytope of a
bipartite graph integral.

If `G` is bipartite, multiplying the rows of one colour class by `-1` turns every edge column into
one with a single entry `1` and a single entry `-1`, while the columns outside the edges are zero;
such a matrix is totally unimodular, and so is `G.incMatrix R` over every commutative ring `R`.

Conversely, a graph that is not bipartite has a cycle `v₀, …, v_{k-1}` of odd length `k`. The
square submatrix of `G.incMatrix ℤ` on the rows `vᵢ` and the columns `s(vᵢ, vᵢ₊₁)` (indices
modulo `k`) is the identity plus the permutation matrix of a cyclic shift. A vector in its kernel
changes sign at each step around the cycle, so vanishes as `k` is odd; and each of its columns
has two entries `1`, so its determinant is even. Hence the determinant is not `0`, `1` or `-1`.

## Main results

* `SimpleGraph.IsBipartite.isTotallyUnimodular_incMatrix`: the incidence matrix of a bipartite
  graph is totally unimodular over every commutative ring.
* `SimpleGraph.isTotallyUnimodular_incMatrix_iff`: `G.incMatrix ℤ` is totally unimodular exactly
  when `G` is bipartite.

## References

* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes (2017), Theorem 8.3.
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The incidence matrix of a bipartite graph is totally unimodular**, over every commutative
ring. -/
theorem IsBipartite.isTotallyUnimodular_incMatrix {R : Type*} [CommRing R]
    (hG : G.IsBipartite) : (G.incMatrix R).IsTotallyUnimodular := by
  obtain ⟨ε, hε, hε₁⟩ := hG.exists_sign (R := SignType)
  -- the vertices of an edge carry opposite signs, so at most one of them carries a given sign
  have hsub (e : Sym2 V) (t : SignType) :
      {v | e ∈ G.incidenceSet v ∧ ε v = t}.Subsingleton := by
    rintro x ⟨hx, hxt⟩ y ⟨hy, hyt⟩
    by_contra hxy
    have hadj : G.Adj x y := by
      rw [← mem_edgeSet, ← (Sym2.mem_and_mem_iff hxy).1 ⟨hx.2, hy.2⟩]
      exact hx.1
    have := hε hadj
    rw [hxt, hyt] at this
    rcases hε₁ y with h | h <;> rw [h] at hyt <;> subst hyt <;> simp at this
  -- after signing the rows, each column is `P.indicator 1 - N.indicator 1`
  have hsigned : (of fun v e ↦ (ε v : R) * G.incMatrix R v e).IsTotallyUnimodular :=
    isTotallyUnimodular_of_col_eq_indicator_sub_indicator fun e ↦
      ⟨_, _, hsub e 1, hsub e (-1), fun v ↦ by
        by_cases he : e ∈ G.incidenceSet v <;> rcases hε₁ v with h | h <;>
          simp [incMatrix_apply', Set.indicator, he, h]⟩
  convert hsigned.signType_mul ε using 1
  ext v e
  rcases hε₁ v with h | h <;> simp [h]

/-- **A graph is bipartite exactly when its incidence matrix is totally unimodular** (over `ℤ`).
The coefficients matter: over `ZMod 3` every minor of the incidence matrix of a triangle lies in
`{0, 1, -1}`. -/
theorem isTotallyUnimodular_incMatrix_iff :
    (G.incMatrix ℤ).IsTotallyUnimodular ↔ G.IsBipartite := by
  refine ⟨fun hTU ↦ ?_, IsBipartite.isTotallyUnimodular_incMatrix⟩
  by_contra hG
  obtain ⟨n, hn, hn₂, ⟨φ⟩⟩ := exists_odd_cycleGraph_isContained_of_not_isBipartite hG
  have : NeZero n := ⟨by omega⟩
  -- the submatrix on the vertices `φ i` and the edges `s(φ j, φ (j + 1))` of the odd cycle
  have hsub : (G.incMatrix ℤ).submatrix φ (fun j ↦ s(φ j, φ (j + 1))) =
      1 + circulant (Pi.single 1 1) := by
    ext i j
    have hadj : G.Adj (φ j) (φ (j + 1)) :=
      φ.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) j)
    rw [submatrix_apply, incMatrix_apply', one_add_circulant_single_apply]
    have hφ (a b : Fin n) : φ a = φ b ↔ a = b := φ.injective.eq_iff
    simp only [mk'_mem_incidenceSet_iff, hφ, hadj, true_and]
    by_cases h₁ : i = j <;> by_cases h₂ : i = j + 1 <;> simp_all
  -- the determinant of this submatrix is nonzero and even, so it is not `0`, `1` or `-1`
  obtain ⟨t, ht⟩ := (isTotallyUnimodular_iff _).1 hTU _ _ (fun j ↦ s(φ j, φ (j + 1)))
  rw [hsub] at ht
  have heven := even_det_one_add_circulant_single_one (m := n)
  cases t
  · exact det_one_add_circulant_single_one_ne_zero hn ht.symm
  · simp [← ht] at heven
  · simp [← ht] at heven

end SimpleGraph
