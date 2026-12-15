/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Combinatorics.LatticePath.Quiver
public import TauCeti.Combinatorics.NonintersectingPaths.Basic
import TauCeti.Combinatorics.NonintersectingPaths.LindstromGesselViennot
import TauCeti.Data.Finset.Inversions

/-!
# Nonintersecting paths in the north-east lattice quiver

Take sources `a i` and sinks `b i` of the north-east lattice quiver `TauCeti.LatticeQuiver`,
indexed by a finite linear order, both moving weakly east and weakly south as `i` grows. If
`i < k` and `σ k < σ i`, the path from `a (σ i)` to `b i` starts weakly south-east of the path from
`a (σ k)` to `b k` and finishes weakly north-west of it, so the two meet
(`TauCeti.LatticeQuiver.exists_mem_vertices_of_crossing`).
Hence only the identity permutation admits vertex-disjoint families, and the
Lindström–Gessel–Viennot lemma `TauCeti.Quiver.det_pathMatrix_eq_disjointWeight` identifies the
determinant of the path matrix with the total weight of the vertex-disjoint families from `a i`
to `b i` (`TauCeti.LatticeQuiver.det_pathMatrix_eq_disjointWeight_of_monotone`).

## References

* I. M. Gessel and X. Viennot, *Binomial determinants, paths, and hook length formulae*, Adv.
  Math. 58 (1985), 300–321.
-/

public section

namespace TauCeti.LatticeQuiver

open _root_.Quiver TauCeti.Quiver

/-- **Lindström–Gessel–Viennot for lattice paths.** If the sources `a i` and the sinks `b i` of
the north-east lattice quiver both move weakly east and weakly south as `i` grows, the determinant
of the path matrix is the total weight of the vertex-disjoint families of paths from `a i` to
`b i`. -/
theorem det_pathMatrix_eq_disjointWeight_of_monotone {R ι : Type*} [CommRing R]
    [Fintype ι] [LinearOrder ι] (w : ∀ {x y : LatticeQuiver}, (x ⟶ y) → R)
    {a b : ι → LatticeQuiver}
    (hax : Monotone fun i ↦ (a i).x) (hay : Antitone fun i ↦ (a i).y)
    (hbx : Monotone fun i ↦ (b i).x) (hby : Antitone fun i ↦ (b i).y) :
    (pathMatrix w a b).det = disjointWeight w a b := by
  refine det_pathMatrix_eq_disjointWeight _ _ _ fun σ hσ P hP ↦ ?_
  -- A permutation other than the identity has an inversion `i < k` with `σ k < σ i`: the path
  -- `P i` then starts weakly south-east of the start of `P k` and ends weakly north-west of its
  -- end.
  obtain ⟨i, k, hik, hσ'⟩ : ∃ i k, i < k ∧ σ k < σ i := by
    by_contra! H
    exact hσ (Equiv.Perm.eq_one_of_monotone (monotone_iff_forall_lt.mpr H))
  obtain ⟨w, hw, hw'⟩ := exists_mem_vertices_of_crossing (P i) (P k) (hax hσ'.le) (hay hσ'.le)
    (hbx hik.le) (hby hik.le)
  exact (isVertexDisjoint_iff P).1 hP hik.ne hw hw'

end TauCeti.LatticeQuiver
