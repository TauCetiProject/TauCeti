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

/-!
# Stanley's determinant for paths with right and down steps

In the grid `TauCeti.RightDownGrid` of right and down steps, weight a right step at height `j` by
`x_j` and a down step by `1` (`TauCeti.RightDownGrid.stepWeight`). The paths from `u` to `v` have
total weight `h(v.x - u.x; u.y, v.y)` (`TauCeti.intervalHsymm`), the complete homogeneous polynomial
of degree `v.x - u.x` in the variables `x_j` for `v.y ≤ j ≤ u.y`, read as `0` when `v.x < u.x` or
`u.y < v.y`. So the path matrix with sources `a i` and sinks `b j` is the matrix of the polynomials
`h((b j).x - (a i).x; (a i).y, (b j).y)` (`TauCeti.RightDownGrid.pathMatrix_stepWeight`).

If the sources and the sinks both move weakly right and weakly up as `i` grows, a family of paths
from `a (σ i)` to `b i` with `σ ≠ 1` is never vertex-disjoint: for an inversion `i < k`,
`σ k < σ i`, the path of index `k` starts weakly left of and below the path of index `i` and ends
weakly right of and above it, so the two meet
(`TauCeti.RightDownGrid.not_isVertexDisjoint_of_monotone`, a case of
`TauCeti.Quiver.not_isVertexDisjoint_of_crossing`).

**Stanley's determinant.** When only the identity type admits vertex-disjoint families, the
Lindström–Gessel–Viennot lemma identifies the total weight of the vertex-disjoint families of paths
from `a i` to `b i` with `det (h((b j).x - (a i).x; (a i).y, (b j).y))`
(`TauCeti.RightDownGrid.disjointWeight_eq_det`); by the above this holds for monotone sources and
sinks (`TauCeti.RightDownGrid.disjointWeight_eq_det_of_monotone`).

The number of paths from `u` to `v` that avoid a finite set `S` is the determinant of the
numbers of paths from the points `u`, `S` to the points `v`, `S`
(`TauCeti.RightDownGrid.card_path_avoiding_eq_det`), a case of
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
* [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0, copyright (c) 2026 Colin Defant):
  `disjointWeight_eq_det` is `EnumerativeCombinatorics.nonintersectingWeight_eq_det` in
  `EnumerativeCombinatorics/LatticePath/LindstromGesselViennot.lean`, and
  `not_isVertexDisjoint_of_monotone` corresponds to
  `EnumerativeCombinatorics.nonintersectingNPaths_comp_perm_eq_empty` in
  `EnumerativeCombinatorics/LatticePath/CrossingPaths.lean`, which treats sources at a common height
  and sinks at height `0`.
-/

public section

namespace TauCeti

open _root_.Quiver TauCeti.Quiver

namespace RightDownGrid

variable {ι κ : Type*}

/-- With the step weights `stepWeight`, the entry `(i, j)` of the path matrix is the complete
homogeneous polynomial `h((b j).x - (a i).x; (a i).y, (b j).y)`, which is `0` when `b j` is not
weakly to the right of and below `a i`. -/
theorem pathMatrix_stepWeight_apply (R : Type*) [CommSemiring R] (a : ι → RightDownGrid)
    (b : κ → RightDownGrid) (i : ι) (j : κ) :
    pathMatrix (stepWeight R) a b i j =
      intervalHsymm R ((b j).x - (a i).x) (a i).y (b j).y := by
  rw [pathMatrix_apply, finsum_path_weight]

/-- With the step weights `stepWeight`, the path matrix is the matrix of the polynomials
`h((b j).x - (a i).x; (a i).y, (b j).y)` (`TauCeti.intervalHsymm`), whose entry `(i, j)` is `0` when
`b j` is not weakly to the right of and below `a i`. -/
@[simp]
theorem pathMatrix_stepWeight (R : Type*) [CommSemiring R] (a : ι → RightDownGrid)
    (b : κ → RightDownGrid) :
    pathMatrix (stepWeight R) a b =
      Matrix.of fun i j ↦ intervalHsymm R ((b j).x - (a i).x) (a i).y (b j).y := by
  ext1 i j
  rw [pathMatrix_stepWeight_apply, Matrix.of_apply]

/-- **Monotone endpoints admit only the identity type.** If the sources `a i` and the sinks `b i`
both move weakly right and weakly up as `i` grows, then for a permutation `σ ≠ 1` no family of
paths from `a (σ i)` to `b i` is vertex-disjoint. -/
theorem not_isVertexDisjoint_of_monotone [LinearOrder ι] [Finite ι] {a b : ι → RightDownGrid}
    (hax : Monotone fun i ↦ (a i).x) (hay : Monotone fun i ↦ (a i).y)
    (hbx : Monotone fun i ↦ (b i).x) (hby : Monotone fun i ↦ (b i).y) {σ : Equiv.Perm ι}
    (hσ : σ ≠ 1) (P : ∀ i, Path (a (σ i)) (b i)) : ¬IsVertexDisjoint P := by
  refine not_isVertexDisjoint_of_crossing (fun s t hst i k hik p q ↦ ?_) hσ P
  -- `q` starts weakly left of and below the start of `p`, and ends weakly right of and above its
  -- end.
  obtain ⟨z, hzq, hzp⟩ :=
    exists_mem_vertices_of_crossing q p (hax hst.le) (hay hst.le) (hbx hik.le) (hby hik.le)
  exact ⟨z, hzp, hzq⟩

variable (R : Type*) [CommRing R]

/-- **Stanley's determinant** (Stanley, Theorem 2.7.1). Suppose that for every permutation
`σ ≠ 1` no family of paths from `a (σ i)` to `b i` is vertex-disjoint. Then the vertex-disjoint
families of paths from `a i` to `b i` have total weight
`det (h((b j).x - (a i).x; (a i).y, (b j).y))`, for the weight `x_j` on a right step at
height `j`. -/
theorem disjointWeight_eq_det [Fintype ι] [DecidableEq ι] (a b : ι → RightDownGrid)
    (h : ∀ σ : Equiv.Perm ι, σ ≠ 1 → ∀ P : ∀ i, Path (a (σ i)) (b i), ¬IsVertexDisjoint P) :
    disjointWeight (stepWeight R) a b =
      (Matrix.of fun i j ↦ intervalHsymm R ((b j).x - (a i).x) (a i).y (b j).y).det := by
  rw [← det_pathMatrix_eq_disjointWeight _ _ _ h, pathMatrix_stepWeight]

/-- **Stanley's determinant for monotone endpoints.** If the sources `a i` and the sinks `b i`
both move weakly right and weakly up as `i` grows, the vertex-disjoint families of paths from `a i`
to `b i` have total weight `det (h((b j).x - (a i).x; (a i).y, (b j).y))`, for the weight `x_j` on
a right step at height `j`. Stanley names the case of x-coordinates strictly and heights weakly
increasing as an example of the hypothesis of his Theorem 2.7.1; here all four are weakly
increasing. -/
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
