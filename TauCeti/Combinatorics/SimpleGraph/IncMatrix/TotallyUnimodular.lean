/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Combinatorics.SimpleGraph.Bipartite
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

open Fin.NatCast in
/-- The identity plus the permutation matrix of the cyclic shift `j ↦ j + 1` of `Fin (n + 3)`
has determinant outside `{0, 1, -1}` when `n + 3` is odd: it is nonsingular, and even. -/
private theorem det_one_add_shift_notMem_range_signType_cast {n : ℕ} (hn : Odd (n + 3)) :
    ((1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℤ) + of fun i j ↦ if i = j + 1 then 1 else 0).det ∉
      Set.range SignType.cast := by
  generalize hM : ((1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℤ) +
    of fun i j ↦ if i = j + 1 then 1 else 0) = M
  have hMapp (i j : Fin (n + 3)) :
      M i j = (if i = j then 1 else 0) + if i = j + 1 then 1 else 0 := by
    rw [← hM, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  -- a vector in the kernel of `M` changes sign at each step around the odd cycle, so vanishes
  have hdet : M.det ≠ 0 := by
    intro h₀
    obtain ⟨v, hv₀, hv⟩ := exists_mulVec_eq_zero_iff.2 h₀
    have step (j : Fin (n + 3)) : v (j + 1) = -v j := by
      have := congrFun hv (j + 1)
      simp only [mulVec, dotProduct, hMapp, add_mul, ite_mul, one_mul, zero_mul, add_left_inj,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Pi.zero_apply] at this
      linarith
    have hpow (j : Fin (n + 3)) (t : ℕ) : v (j + (t : Fin (n + 3))) = (-1) ^ t * v j := by
      induction t with
      | zero => simp
      | succ t ih => rw [Nat.cast_succ, ← add_assoc, step, ih, pow_succ]; ring
    refine hv₀ (funext fun j ↦ ?_)
    have := hpow j (n + 3)
    rw [Fin.natCast_self, add_zero, hn.neg_one_pow] at this
    simp only [Pi.zero_apply]
    linarith
  -- each column of `M` has two entries `1`, so `det M` vanishes modulo `2`
  have heven : ((M.det : ℤ) : ZMod 2) = 0 := by
    rw [← eq_intCast (Int.castRingHom (ZMod 2)), RingHom.map_det]
    refine exists_vecMul_eq_zero_iff.1 ⟨1, one_ne_zero, funext fun j ↦ ?_⟩
    have hcol : ∑ i, M i j = 2 := by
      simp only [hMapp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    simp only [vecMul, dotProduct, Pi.one_apply, one_mul, RingHom.mapMatrix_apply, map_apply,
      ← map_sum, hcol, Pi.zero_apply]
    decide
  rintro ⟨s, hs⟩
  cases s
  · exact hdet hs.symm
  · rw [← hs] at heven
    simp at heven
  · rw [← hs] at heven
    simp at heven

/-- **A graph is bipartite exactly when its incidence matrix is totally unimodular** (over `ℤ`).
The coefficients matter: over `ZMod 3` every minor of the incidence matrix of a triangle lies in
`{0, 1, -1}`. -/
theorem isTotallyUnimodular_incMatrix_iff :
    (G.incMatrix ℤ).IsTotallyUnimodular ↔ G.IsBipartite := by
  refine ⟨fun hTU ↦ ?_, IsBipartite.isTotallyUnimodular_incMatrix⟩
  rw [isBipartite_iff_forall_isCycle_even_length]
  intro v p hp
  by_contra hodd
  obtain ⟨n, hn⟩ : ∃ n, p.length = n + 3 := ⟨p.length - 3, by have := hp.three_le_length; omega⟩
  obtain ⟨φ⟩ := (cycleGraph_isContained_iff (by omega)).2 ⟨v, p, hp, hn⟩
  -- the submatrix on the vertices `φ i` and the edges `s(φ j, φ (j + 1))` of the odd cycle
  have hsub : (G.incMatrix ℤ).submatrix φ (fun j ↦ s(φ j, φ (j + 1))) =
      1 + of fun i j ↦ if i = j + 1 then 1 else 0 := by
    ext i j
    have hadj : G.Adj (φ j) (φ (j + 1)) := φ.toHom.map_adj (by simp [cycleGraph_adj])
    rw [submatrix_apply, incMatrix_apply', Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    have hφ (a b : Fin (n + 3)) : φ a = φ b ↔ a = b := φ.injective.eq_iff
    simp only [mk'_mem_incidenceSet_iff, hφ, hadj, true_and]
    by_cases h₁ : i = j <;> by_cases h₂ : i = j + 1 <;> simp_all
  exact det_one_add_shift_notMem_range_signType_cast (hn ▸ Nat.not_even_iff_odd.1 hodd)
    (hsub ▸ (isTotallyUnimodular_iff _).1 hTU _ _ _)

end SimpleGraph
