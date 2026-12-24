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
# Nonintersecting lattice paths with right and down steps

Take sources `a i` and sinks `b i` in the grid `TauCeti.RightDownGrid` of right and down unit steps
on `ℕ × ℕ`, and give a right step at height `j` the weight `x_j` and a down step the weight `1`. The
entry `(i, j)` of the path matrix is then the complete homogeneous polynomial
`h((b j).x - (a i).x; (a i).y, (b j).y)` (`TauCeti.RightDownGrid.pathMatrix_stepWeight`), where
`h(m; c, d)` is `TauCeti.intervalHsymm`, of degree `m` in the variables `x_d, …, x_c`, and is `0`
for `m < 0` or `c < d`. If only the identity permutation admits
vertex-disjoint families, the Lindström–Gessel–Viennot lemma says that the total weight of the
vertex-disjoint families of paths from `a i` to `b i` is the determinant of this matrix. This is
Stanley's Theorem 2.7.1 (`TauCeti.RightDownGrid.disjointWeight_eq_det`).

The hypothesis holds when both coordinates of the sources and of the sinks increase weakly with the
index, because two paths that join their sources to their sinks in the opposite order cross
(`TauCeti.RightDownGrid.not_isVertexDisjoint_of_monotone`,
`TauCeti.RightDownGrid.disjointWeight_eq_det_of_monotone`).

The number of paths that avoid a finite set `S` of points is a determinant of numbers of paths
(`TauCeti.RightDownGrid.card_path_avoiding_eq_det`).

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press (2012),
  Theorem 2.7.1 and Example 2.7.2.
* C. Krattenthaler, *Lattice path enumeration*, in *Handbook of Enumerative Combinatorics*,
  CRC Press (2015), Corollary 10.13.2.
* I. M. Gessel and X. Viennot, *Binomial determinants, paths, and hook length formulae*, Adv.
  Math. 58 (1985), 300–321.
* [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0, copyright (c) 2026 Colin Defant):
  `disjointWeight_eq_det` is `EnumerativeCombinatorics.nonintersectingWeight_eq_det` in
  `EnumerativeCombinatorics/LatticePath/LindstromGesselViennot.lean`, and
  `not_isVertexDisjoint_of_monotone` follows
  `EnumerativeCombinatorics.nonintersectingNPaths_comp_perm_eq_empty` in
  `EnumerativeCombinatorics/LatticePath/CrossingPaths.lean`, which treats sources at a common height
  and sinks at height `0`.
-/

public section

namespace TauCeti.RightDownGrid

open _root_.Quiver TauCeti.Quiver

/-- For the step weights `stepWeight`, the entry `(i, j)` of the path matrix is the complete
homogeneous polynomial `h((b j).x - (a i).x; (a i).y, (b j).y)`. -/
@[simp]
theorem pathMatrix_stepWeight (R : Type*) [CommSemiring R] {ι κ : Type*} (a : ι → RightDownGrid)
    (b : κ → RightDownGrid) :
    pathMatrix (stepWeight R) a b =
      Matrix.of fun i j ↦ intervalHsymm R (((b j).x : ℤ) - (a i).x) (a i).y (b j).y := by
  ext1 i j
  rw [pathMatrix_apply, finsum_path_weight, Matrix.of_apply]

/-- **Monotone endpoints admit only the identity permutation.** If both coordinates of the sources
`a i` and of the sinks `b i` increase weakly with `i`, then for a permutation `σ ≠ 1` no family of
paths from `a (σ i)` to `b i` is vertex-disjoint. -/
theorem not_isVertexDisjoint_of_monotone {ι : Type*} [Finite ι] [LinearOrder ι]
    {a b : ι → RightDownGrid} (hax : Monotone fun i ↦ (a i).x) (hay : Monotone fun i ↦ (a i).y)
    (hbx : Monotone fun i ↦ (b i).x) (hby : Monotone fun i ↦ (b i).y) {σ : Equiv.Perm ι}
    (hσ : σ ≠ 1) (P : ∀ i, Path (a (σ i)) (b i)) : ¬IsVertexDisjoint P := by
  refine not_isVertexDisjoint_of_crossing (fun s t hst i k hik p q ↦ ?_) hσ P
  obtain ⟨z, hzq, hzp⟩ :=
    exists_mem_vertices_of_crossing q p (hax hst.le) (hay hst.le) (hbx hik.le) (hby hik.le)
  exact ⟨z, hzp, hzq⟩

section CommRing

variable (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]

/-- **Stanley's determinant** (Stanley, Theorem 2.7.1). Suppose that for a permutation `σ ≠ 1` no
family of paths from `a (σ i)` to `b i` is vertex-disjoint. Weight a right step at height `j` by
`x_j` and a down step by `1`. Then the vertex-disjoint families of paths from `a i` to `b i` have
total weight `det (h((b j).x - (a i).x; (a i).y, (b j).y))`. -/
theorem disjointWeight_eq_det [DecidableEq ι] (a b : ι → RightDownGrid)
    (h : ∀ σ : Equiv.Perm ι, σ ≠ 1 → ∀ P : ∀ i, Path (a (σ i)) (b i), ¬IsVertexDisjoint P) :
    disjointWeight (stepWeight R) a b =
      (Matrix.of fun i j ↦
        intervalHsymm R (((b j).x : ℤ) - (a i).x) (a i).y (b j).y).det := by
  rw [← det_pathMatrix_eq_disjointWeight _ _ _ h, pathMatrix_stepWeight]

/-- **Stanley's determinant for monotone endpoints.** If both coordinates of the sources `a i` and
of the sinks `b i` increase weakly with `i`, the vertex-disjoint families of paths from `a i` to
`b i` have total weight `det (h((b j).x - (a i).x; (a i).y, (b j).y))`. -/
theorem disjointWeight_eq_det_of_monotone [LinearOrder ι] {a b : ι → RightDownGrid}
    (hax : Monotone fun i ↦ (a i).x) (hay : Monotone fun i ↦ (a i).y)
    (hbx : Monotone fun i ↦ (b i).x) (hby : Monotone fun i ↦ (b i).y) :
    disjointWeight (stepWeight R) a b =
      (Matrix.of fun i j ↦
        intervalHsymm R (((b j).x : ℤ) - (a i).x) (a i).y (b j).y).det :=
  disjointWeight_eq_det R a b fun _ ↦ not_isVertexDisjoint_of_monotone hax hay hbx hby

end CommRing

/-- **Counting paths that avoid points** (Stanley, Example 2.7.2). The number of paths with right
and down steps from `u` to `v` through no point of the finite set `S` is the determinant of the
matrix of the numbers of paths from the points `u`, `S` to the points `v`, `S`, indexed by
`Option S` with `none` the index of `u` and of `v`. -/
theorem card_path_avoiding_eq_det {R : Type*} [CommRing R] (u v : RightDownGrid)
    (S : Finset RightDownGrid) :
    (Nat.card {p : Path u v // ∀ z ∈ p.vertices, z ∉ S} : R) =
      (Matrix.of fun i j : Option S ↦
        (latticePathCount
          (((j.elim v (↑) : RightDownGrid).x : ℤ) - (i.elim u (↑) : RightDownGrid).x)
          (((i.elim u (↑) : RightDownGrid).y : ℤ) - (j.elim v (↑) : RightDownGrid).y) :
            R)).det := by
  simp only [TauCeti.Quiver.card_path_avoiding_eq_det, card_path]

end TauCeti.RightDownGrid
