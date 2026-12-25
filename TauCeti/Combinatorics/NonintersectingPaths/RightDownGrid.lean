/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Combinatorics.LatticePath.RightDownGrid
public import TauCeti.Combinatorics.NonintersectingPaths.Basic
import TauCeti.Combinatorics.NonintersectingPaths.Avoiding
import TauCeti.Combinatorics.NonintersectingPaths.LindstromGesselViennot
import TauCeti.Data.Finset.Inversions

/-!
# Stanley's determinant for paths with right and down steps

In the grid `TauCeti.RightDownGrid` of right and down steps, weight a right step at height `j` by
`x_j` and a down step by `1` (`TauCeti.RightDownGrid.stepWeight`). The paths from `u` to `v` have
total weight `h(v.x - u.x; u.y, v.y)` (`TauCeti.intervalHsymm`), so the path matrix with sources
`a i` and sinks `b j` is the matrix of these complete homogeneous polynomials
(`TauCeti.RightDownGrid.pathMatrix_stepWeight_apply`).

If the sources and the sinks both move weakly right and weakly up as `i` grows, a family of paths
from `a (σ i)` to `b i` with `σ ≠ 1` is never vertex-disjoint: for an inversion `i < k`,
`σ k < σ i`, the path of index `k` starts weakly left of and below the path of index `i` and ends
weakly right of and above it, so the two meet
(`TauCeti.RightDownGrid.not_isVertexDisjoint_of_monotone`).

**Stanley's determinant.** When only the identity type admits vertex-disjoint families, the
Lindström–Gessel–Viennot lemma identifies the total weight of the vertex-disjoint families of paths
from `a i` to `b i` with `det (h((b j).x - (a i).x; (a i).y, (b j).y))`
(`TauCeti.RightDownGrid.disjointWeight_eq_det`); by the above this holds for monotone sources and
sinks (`TauCeti.RightDownGrid.disjointWeight_eq_det_of_monotone`).

With unit weights the path matrix counts paths, by lattice path counts
(`TauCeti.RightDownGrid.pathMatrix_one_apply`), and the number of paths from `u` to `v` that avoid
a finite set `S` is the determinant of the numbers of paths from the points `u`, `S` to the points
`v`, `S` (`TauCeti.RightDownGrid.card_path_avoiding_eq_det`), a case of
`TauCeti.Quiver.card_path_avoiding_eq_det` for arbitrary quivers.

Stanley permutes the sinks: his families of type `w` join the `i`-th source to the `w(i)`-th sink.
They are the families of type `w⁻¹` here.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press (2012),
  Section 2.7: Theorem 2.7.1 and Example 2.7.2.
* C. Krattenthaler, *Lattice path enumeration*, in *Handbook of Enumerative Combinatorics*,
  CRC Press (2015), Section 10.13: Corollary 10.13.2 and Theorem 10.13.3.
* I. M. Gessel and X. Viennot, *Binomial determinants, paths, and hook length formulae*, Adv.
  Math. 58 (1985), 300–321.
-/

public section

namespace TauCeti

open _root_.Quiver TauCeti.Quiver

namespace RightDownGrid

variable {ι κ : Type*}

/-- With the step weights `stepWeight`, the entry `(i, j)` of the path matrix is the complete
homogeneous polynomial `h((b j).x - (a i).x; (a i).y, (b j).y)`. -/
theorem pathMatrix_stepWeight_apply (R : Type*) [CommSemiring R] (a : ι → RightDownGrid)
    (b : κ → RightDownGrid) (i : ι) (j : κ) :
    pathMatrix (stepWeight R) a b i j =
      intervalHsymm R ((b j).x - (a i).x) (a i).y (b j).y := by
  rw [pathMatrix_apply, finsum_path_weight]

/-- With unit arrow weights, the entry `(i, j)` of the path matrix is the number of paths from
`a i` to `b j`, the lattice path count of `(b j).x - (a i).x` right and `(a i).y - (b j).y` down
steps. -/
theorem pathMatrix_one_apply {R : Type*} [Semiring R] (a : ι → RightDownGrid)
    (b : κ → RightDownGrid) (i : ι) (j : κ) :
    pathMatrix (fun _ ↦ (1 : R)) a b i j =
      latticePathCount ((b j).x - (a i).x) ((a i).y - (b j).y) := by
  rw [TauCeti.Quiver.pathMatrix_one_apply, card_path]

/-- **Monotone endpoints admit only the identity type.** If the sources `a i` and the sinks `b i`
both move weakly right and weakly up as `i` grows, then for a permutation `σ ≠ 1` no family of
paths from `a (σ i)` to `b i` is vertex-disjoint. -/
theorem not_isVertexDisjoint_of_monotone [LinearOrder ι] [Finite ι] {a b : ι → RightDownGrid}
    (hax : Monotone fun i ↦ (a i).x) (hay : Monotone fun i ↦ (a i).y)
    (hbx : Monotone fun i ↦ (b i).x) (hby : Monotone fun i ↦ (b i).y) {σ : Equiv.Perm ι}
    (hσ : σ ≠ 1) (P : ∀ i, Path (a (σ i)) (b i)) : ¬IsVertexDisjoint P := by
  intro hP
  -- An adjacent inversion `i ⋖ k`, `σ k < σ i`: the path `P k` starts weakly left of and below
  -- the start of `P i` and ends weakly right of and above its end.
  obtain ⟨i, k, hik, hσ'⟩ := exists_covBy_inversion_of_not_monotone (f := σ)
    fun h ↦ hσ (Equiv.Perm.eq_one_of_monotone h)
  obtain ⟨z, hzk, hzi⟩ := exists_mem_vertices_of_crossing (P k) (P i) (hax hσ'.le) (hay hσ'.le)
    (hbx hik.lt.le) (hby hik.lt.le)
  exact (isVertexDisjoint_iff P).1 hP hik.ne hzi hzk

variable (R : Type*) [CommRing R]

/-- **Stanley's determinant.** Suppose that for every permutation `σ ≠ 1` no family of paths from
`a (σ i)` to `b i` is vertex-disjoint. Then the vertex-disjoint families of paths from `a i` to
`b i` have total weight `det (h((b j).x - (a i).x; (a i).y, (b j).y))`, for the weight `x_j` on a
right step at height `j`. -/
theorem disjointWeight_eq_det [Fintype ι] [DecidableEq ι] (a b : ι → RightDownGrid)
    (h : ∀ σ : Equiv.Perm ι, σ ≠ 1 → ∀ P : ∀ i, Path (a (σ i)) (b i), ¬IsVertexDisjoint P) :
    disjointWeight (stepWeight R) a b =
      (Matrix.of fun i j ↦ intervalHsymm R ((b j).x - (a i).x) (a i).y (b j).y).det := by
  rw [← det_pathMatrix_eq_disjointWeight _ _ _ h]
  congr 1
  ext i j
  rw [pathMatrix_stepWeight_apply, Matrix.of_apply]

/-- **Stanley's determinant for monotone endpoints** (Stanley, Theorem 2.7.1). If the sources
`a i` and the sinks `b i` both move weakly right and weakly up as `i` grows, the vertex-disjoint
families of paths from `a i` to `b i` have total weight
`det (h((b j).x - (a i).x; (a i).y, (b j).y))`, for the weight `x_j` on a right step at
height `j`. -/
theorem disjointWeight_eq_det_of_monotone [Fintype ι] [LinearOrder ι] {a b : ι → RightDownGrid}
    (hax : Monotone fun i ↦ (a i).x) (hay : Monotone fun i ↦ (a i).y)
    (hbx : Monotone fun i ↦ (b i).x) (hby : Monotone fun i ↦ (b i).y) :
    disjointWeight (stepWeight R) a b =
      (Matrix.of fun i j ↦ intervalHsymm R ((b j).x - (a i).x) (a i).y (b j).y).det :=
  disjointWeight_eq_det R a b fun _ hσ P ↦ not_isVertexDisjoint_of_monotone hax hay hbx hby hσ P

/-- **Counting paths that avoid points** (Stanley, Example 2.7.2). The number of paths with right
and down steps from `u` to `v` through no point of the finite set `S` is the determinant of the
matrix of the numbers of paths from the points `u`, `S` to the points `v`, `S`, indexed by
`Option S` with `none` the index of `u` and of `v`. -/
theorem card_path_avoiding_eq_det (u v : RightDownGrid) (S : Finset RightDownGrid) :
    (Nat.card {p : Path u v // ∀ z ∈ p.vertices, z ∉ S} : R) =
      (Matrix.of fun i j : Option S ↦
        (latticePathCount ((j.elim v (↑) : RightDownGrid).x - (i.elim u (↑) : RightDownGrid).x)
          ((i.elim u (↑) : RightDownGrid).y - (j.elim v (↑) : RightDownGrid).y) : R)).det := by
  simp only [TauCeti.Quiver.card_path_avoiding_eq_det, card_path]

end RightDownGrid

end TauCeti
