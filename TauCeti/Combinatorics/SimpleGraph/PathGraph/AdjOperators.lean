/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum

/-!
# Hermitian operators from the adjacency matrix of the path graph

This file defines, under `TauCeti.PathAdj`, matrices on `Fin N` built from the path graph `P_N`:
- `pathAdj N` : the real adjacency matrix `A(P_N)` of the `N`-vertex path graph.
- `scaledPathAdj t N` : the matrix `-t · A(P_N)`.
- `linearDiagonal a N` : the diagonal matrix with entries `a (i + 1)`.
- `normalizedPathSinVecOne d` : the vector `pathSinVec d 1`, normalized to unit norm when `1 ≤ d`
  and equal to `0` when `d = 0`.

It proves symmetry (`IsHermitian`) of `pathAdj`, `scaledPathAdj`, and `linearDiagonal`.

The matrices are real symmetric, hence Hermitian. Reading `⟨v, M v⟩` as a quadratic form requires
a unit vector `v`; the definitions here do not normalize their input.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.4,
  p. 9.
-/

public section

open Matrix Real

namespace TauCeti.PathAdj

/-- The real adjacency matrix `A(P_N)` of the `N`-vertex path graph. -/
noncomputable def pathAdj (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (SimpleGraph.pathGraph N).adjMatrix ℝ

/-- `pathAdj N = (SimpleGraph.pathGraph N).adjMatrix ℝ`. -/
theorem pathAdj_def (N : ℕ) : pathAdj N = (SimpleGraph.pathGraph N).adjMatrix ℝ :=
  (rfl)

/-- The matrix `-t · A(P_N)` for a real scalar `t`. -/
noncomputable def scaledPathAdj (t : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (-t) • pathAdj N

/-- `scaledPathAdj t N = (-t) • pathAdj N`. -/
theorem scaledPathAdj_def (t : ℝ) (N : ℕ) : scaledPathAdj t N = (-t) • pathAdj N :=
  (rfl)

/-- The diagonal matrix on `Fin N` with entries `a (i + 1)`. -/
noncomputable def linearDiagonal (a : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i : Fin N => a * ((i : ℝ) + 1)

/-- `linearDiagonal a N = Matrix.diagonal fun i : Fin N => a * ((i : ℝ) + 1)`. -/
theorem linearDiagonal_def (a : ℝ) (N : ℕ) :
    linearDiagonal a N = Matrix.diagonal fun i : Fin N => a * ((i : ℝ) + 1) :=
  (rfl)

/-- Diagonal entries of `linearDiagonal a N`: `linearDiagonal a N i i = a * ((i : ℝ) + 1)`. -/
@[simp]
theorem linearDiagonal_apply_eq (a : ℝ) (N : ℕ) (i : Fin N) :
    linearDiagonal a N i i = a * ((i : ℝ) + 1) := by
  simp [linearDiagonal_def]

/-- Off-diagonal entries of `linearDiagonal a N` vanish. -/
@[simp]
theorem linearDiagonal_apply_ne (a : ℝ) (N : ℕ) {i j : Fin N} (h : i ≠ j) :
    linearDiagonal a N i j = 0 := by
  simp [linearDiagonal_def, Matrix.diagonal_apply_ne _ h]

/-- The entries of `linearDiagonal a N`: `a (i + 1)` on the diagonal, `0` off it. -/
theorem linearDiagonal_apply (a : ℝ) (N : ℕ) (i j : Fin N) :
    linearDiagonal a N i j = if i = j then a * ((i : ℝ) + 1) else 0 := by
  simp [linearDiagonal_def, Matrix.diagonal_apply]

/-- The vector `pathSinVec d 1`, normalized to unit norm for `1 ≤ d` and equal to `0` for
`d = 0`. -/
noncomputable def normalizedPathSinVecOne (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  NormedSpace.normalize (WithLp.toLp 2 (pathSinVec d 1))

/-- `normalizedPathSinVecOne d = NormedSpace.normalize (WithLp.toLp 2 (pathSinVec d 1))`. -/
theorem normalizedPathSinVecOne_def (d : ℕ) :
    normalizedPathSinVecOne d = NormedSpace.normalize (WithLp.toLp 2 (pathSinVec d 1)) :=
  (rfl)

/-- The adjacency matrix `pathAdj N` is symmetric (`IsHermitian`). -/
theorem isHermitian_pathAdj (N : ℕ) : (pathAdj N).IsHermitian :=
  (SimpleGraph.pathGraph N).isHermitian_adjMatrix ℝ

/-- The matrix `scaledPathAdj t N` is symmetric (`IsHermitian`). -/
theorem isHermitian_scaledPathAdj (t : ℝ) (N : ℕ) : (scaledPathAdj t N).IsHermitian := by
  unfold scaledPathAdj
  exact (isHermitian_pathAdj N).smul (IsSelfAdjoint.all (-t))

/-- The matrix `linearDiagonal a N` is symmetric (`IsHermitian`). -/
theorem isHermitian_linearDiagonal (a : ℝ) (N : ℕ) : (linearDiagonal a N).IsHermitian := by
  unfold linearDiagonal
  exact Matrix.isHermitian_diagonal _

end TauCeti.PathAdj
