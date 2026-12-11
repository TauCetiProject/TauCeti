/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Tournament.Basic
public import TauCeti.Combinatorics.Digraph.AdjMatrix
public import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import TauCeti.LinearAlgebra.Matrix.Determinant.AddSmulOne
import Mathlib.Algebra.CharP.Two

/-!
# Dominance-matrix identities for tournaments

For the dominance matrix `A` of a tournament, `A + Aᵀ + 1` is the all-ones matrix.
In characteristic two, replacing each column of `A` in turn by ones and summing the
determinants gives the sum of the proper principal minors of `A`. The same identity is
available on every induced tournament. This is the determinant reduction used in the parity
proof of Rédei's theorem on the number of spanning paths.

## References

* J. W. Moon, *Topics on Tournaments*, 1968, proof of Theorem 14, pp. 28–31.
-/

public section

namespace Digraph.IsTournament

open Matrix

variable {V R : Type*} {T : Digraph V}

variable [DecidableRel T.Adj]

/-- The dominance matrix plus its transpose and the identity is the all-ones matrix. -/
theorem adjMatrix_add_transpose_add_one [AddZeroClass R] [One R] [DecidableEq V]
    (hT : T.IsTournament) :
    T.adjMatrix R + (T.adjMatrix R)ᵀ + 1 = Matrix.of (fun _ _ => 1) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [hT.not_adj_self]
  · have h := hT.adj_iff_not_adj hij
    simp only [Matrix.add_apply, transpose_apply, adjMatrix_apply, Matrix.one_apply,
      ite_eq_right hij, Matrix.of_apply, add_zero]
    by_cases ha : T.Adj i j <;> simp_all

/-- In characteristic two, adding the all-ones matrix to a dominance matrix gives its
transpose plus the identity. -/
theorem adjMatrix_add_allOnes [Semiring R] [CharP R 2] [DecidableEq V]
    (hT : T.IsTournament) :
    T.adjMatrix R + Matrix.of (fun _ _ => 1) = (T.adjMatrix R + 1)ᵀ := by
  rw [← hT.adjMatrix_add_transpose_add_one]
  ext i j
  simp [Matrix.one_apply, eq_comm, ← add_assoc, CharTwo.add_self_eq_zero]

/-- **Moon's principal-minor reduction.** Over a commutative ring of characteristic two,
the sum of the determinants obtained by replacing one column of a tournament's dominance
matrix by ones equals the sum of its proper principal minors. For a nonempty vertex type,
the empty minor contributes one.
No lower bound on the number of vertices is needed. -/
theorem sum_det_updateCol_eq_sum_proper_principalMinor [Fintype V] [DecidableEq V]
    [CommRing R] [CharP R 2] (hT : T.IsTournament) :
    (∑ k, ((T.adjMatrix R).updateCol k (fun _ => 1)).det) =
      ∑ s : Finset V with s ≠ Finset.univ, (T.adjMatrix R).principalMinor s := by
  let A := T.adjMatrix R
  have hones : vecMulVec (fun _ : V => (1 : R)) (fun _ : V => 1) =
      Matrix.of (fun _ _ => 1) := by
    ext i j
    simp [vecMulVec_apply]
  have hdet : (A + Matrix.of (fun _ _ => 1)).det =
      A.det + ∑ k, (A.updateCol k (fun _ => 1)).det := by
    simpa only [hones, one_mul] using
      det_add_vecMulVec_eq_add_sum_det_updateCol A (fun _ => 1) (fun _ => 1)
  have hmin : (A + 1).det = ∑ s : Finset V, A.principalMinor s := by
    simpa using det_add_smul_one_eq_sum_principalMinor A (1 : R)
  have hfull : (∑ s : Finset V, A.principalMinor s) =
      A.det + ∑ s : Finset V with s ≠ Finset.univ, A.principalMinor s := by
    rw [← A.principalMinor_univ, Finset.filter_ne']
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ)).symm
  rw [hT.adjMatrix_add_allOnes, det_transpose, hmin, hfull] at hdet
  exact add_left_cancel hdet.symm

end Digraph.IsTournament
