/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# The normalized adjacency matrix of the path and the matrix of equally spaced points

For `d : ℕ`, `pathTransport d` is the adjacency matrix of `pathGraph d` divided by its largest
eigenvalue `2 cos (π / (d + 1))`, and `pathPosition d` is the diagonal matrix with the equally
spaced entries `p_j = (2 j - (d + 1)) / (d - 1)`, `j = 1, …, d`, running from `-1` to `1` when
`2 ≤ d`.

## Main statements

* `SimpleGraph.pathTransport_exchange`: the exchange matrix `J` fixes `pathTransport d`.
* `SimpleGraph.pathPosition_exchange`: `J` sends `pathPosition d` to its negative.
* `SimpleGraph.pathTransport_commutator_apply`: the commutator of `pathTransport d` and
  `pathPosition d` is the tridiagonal antisymmetric Toeplitz matrix with the entries
  `± 2 / ((d - 1) * (2 cos (π / (d + 1))))` on the adjacent pairs.

The exchange matrix `J` acts as `Matrix.reindex Fin.revPerm Fin.revPerm`.
-/

public section

open Matrix

namespace SimpleGraph

/-- The adjacency matrix of `pathGraph d` divided by `2 cos (π / (d + 1))`. -/
noncomputable def pathTransport (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (2 * Real.cos (Real.pi / (d + 1)))⁻¹ • (pathGraph d).adjMatrix ℝ

/-- The diagonal matrix `diag (p_j)` with `p_j = (2 j - (d + 1)) / (d - 1)`, `j = 1, …, d`. -/
noncomputable def pathPosition (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun j => (2 * ((j : ℝ) + 1) - (d + 1)) / (d - 1)

/-- The exchange matrix `J` fixes `pathTransport d`: `J T J = T`. -/
theorem pathTransport_exchange (d : ℕ) :
    Matrix.reindex (Fin.revPerm : Equiv.Perm (Fin d)) Fin.revPerm (pathTransport d) =
      pathTransport d := by
  ext i j
  simp only [pathTransport, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    SimpleGraph.adjMatrix_apply, pathGraph_adj, Fin.revPerm_symm, Fin.revPerm_apply,
    Fin.val_rev]
  have hi := i.2
  have hj := j.2
  congr 2
  exact propext (by omega)

/-- The exchange matrix `J` sends `pathPosition d` to its negative: `J P J = -P`. -/
theorem pathPosition_exchange (d : ℕ) :
    Matrix.reindex (Fin.revPerm : Equiv.Perm (Fin d)) Fin.revPerm (pathPosition d) =
      -pathPosition d := by
  ext i j
  simp only [pathPosition, Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv,
    Matrix.neg_apply, Matrix.diagonal_apply, Fin.revPerm_symm]
  by_cases h : i = j
  · subst h
    have hi := i.2
    have hr : ((Fin.rev i : Fin d) : ℝ) = (d : ℝ) - 1 - i := by
      rw [Fin.val_rev]
      push_cast [Nat.cast_sub (by omega : (i : ℕ) + 1 ≤ d)]
      ring
    simp only [ite_true, Function.comp_apply, Fin.revPerm_apply, hr]
    rw [← neg_div]
    congr 1
    ring
  · simp [h]

/-- The commutator of `pathTransport d` and `pathPosition d`:
`± 2 / ((d - 1) * 2 cos (π / (d + 1)))` on adjacent pairs, `0` elsewhere. -/
theorem pathTransport_commutator_apply (d : ℕ) (i j : Fin d) :
    (pathTransport d * pathPosition d - pathPosition d * pathTransport d) i j =
      if (pathGraph d).Adj i j then
        (if i < j then (1 : ℝ) else -1) * (2 / ((d - 1) * (2 * Real.cos (Real.pi / (d + 1)))))
      else 0 := by
  simp only [pathTransport, pathPosition, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.smul_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
  by_cases hadj : (pathGraph d).Adj i j
  · simp only [hadj, ite_true]
    have h := pathGraph_adj.mp hadj
    rcases h with h | h
    · have hlt : i < j := by rw [Fin.lt_def]; omega
      have hv : (j : ℝ) = i + 1 := by exact_mod_cast h.symm
      simp only [hlt, ite_true, hv]
      field_simp
      ring
    · have hlt : ¬ i < j := by rw [Fin.lt_def]; omega
      have hv : (i : ℝ) = j + 1 := by exact_mod_cast h.symm
      simp only [hlt, ite_false, hv]
      field_simp
      ring
  · simp [hadj]

end SimpleGraph
