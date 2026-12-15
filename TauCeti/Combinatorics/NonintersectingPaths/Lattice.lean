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
import TauCeti.Combinatorics.Quiver.Path.Weight
import TauCeti.Data.Finset.Inversions

/-!
# Nonintersecting paths in the lattice quiver

In the north-east lattice quiver `TauCeti.LatticeQuiver`, suppose that, as the index `i` grows, the
sources `u i` and the sinks `v i` both move weakly north-west. For a permutation `σ ≠ 1` pick an
inversion `i < k` with `σ k < σ i`: the path from `u (σ k)` to `v k` starts weakly south-east of the
path from `u (σ i)` to `v i` and finishes weakly north-west of it, so the two paths meet
(`TauCeti.LatticeQuiver.exists_mem_vertices_of_crossing`). Only the identity permutation therefore
admits vertex-disjoint families, and the Lindström–Gessel–Viennot lemma identifies the determinant
of the path matrix with the total weight of the vertex-disjoint families from `u i` to `v i`
(`TauCeti.LatticeQuiver.det_pathMatrix_eq_disjointWeight`), for any arrow weights.

With unit weights the entries of the path matrix are the lattice path counts
`TauCeti.latticePathCount` of the coordinate differences
(`TauCeti.LatticeQuiver.pathMatrix_one_apply`). Taking the sources `(μ i - i, b i)` and the sinks
`(λ i - i, a i)` for weakly decreasing `λ`, `μ` and weakly increasing `a`, `b`, the determinant of
the matrix
`latticePathCount (λ i - μ j - i + j) (a i - b j)` is the number of vertex-disjoint families of
lattice paths from `(μ i - i, b i)` to `(λ i - i, a i)`
(`TauCeti.det_latticePathCount_eq_disjointWeight`). This is the determinant of Krattenthaler's count
of flagged skew tableaux (Theorem 10.13.3), which reads row `i` of a semistandard skew tableau of
shape `λ / μ` with entries in `[b i, a i]` as the heights of the east steps of a path from
`(μ i - i, b i)` to `(λ i - i, a i)`.

## References

* I. M. Gessel and X. Viennot, *Binomial determinants, paths, and hook length formulae*, Adv.
  Math. 58 (1985), 300–321.
* C. Krattenthaler, *Lattice path enumeration*, in *Handbook of Enumerative Combinatorics*,
  CRC Press (2015), Section 10.13: Corollary 10.13.2 and Theorem 10.13.3.
-/

public section

namespace TauCeti

open _root_.Quiver TauCeti.Quiver

namespace LatticeQuiver

/-- With unit arrow weights, the entry `(i, j)` of the path matrix is the number of lattice paths
from `u i` to `v j`, the lattice path count of the coordinate differences. -/
theorem pathMatrix_one_apply {R ι κ : Type*} [Semiring R] (u : ι → LatticeQuiver)
    (v : κ → LatticeQuiver) (i : ι) (j : κ) :
    pathMatrix (fun _ ↦ (1 : R)) u v i j =
      latticePathCount ((v j).x - (u i).x) ((v j).y - (u i).y) := by
  rw [pathMatrix_apply, ← card_path_eq_latticePathCount]
  simp only [Path.weight_const, one_pow]
  let := Fintype.ofFinite (Path (u i) (v j))
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_one,
    Nat.card_eq_fintype_card]

/-- **Nonintersecting lattice paths** (Gessel–Viennot). If, as the index grows, the sources `u i`
and the sinks `v i` both move weakly north-west, then for any arrow weights the determinant of the
path matrix is the total weight of the vertex-disjoint families of lattice paths from `u i` to
`v i`. -/
theorem det_pathMatrix_eq_disjointWeight {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι]
    (w : ∀ {x y : LatticeQuiver}, (x ⟶ y) → R) {u v : ι → LatticeQuiver}
    (hux : Antitone fun i ↦ (u i).x) (huy : Monotone fun i ↦ (u i).y)
    (hvx : Antitone fun i ↦ (v i).x) (hvy : Monotone fun i ↦ (v i).y) :
    (pathMatrix w u v).det = disjointWeight w u v := by
  refine Quiver.det_pathMatrix_eq_disjointWeight w u v fun σ hσ P hP ↦ ?_
  -- At an inversion `i < k`, `σ k < σ i`, the path `P k` starts weakly south-east of `P i` and
  -- finishes weakly north-west of it, so the two paths meet.
  obtain ⟨i, k, hik, hσk⟩ :=
    exists_covBy_inversion_of_not_monotone (mt Equiv.Perm.eq_one_of_monotone hσ)
  obtain ⟨x, hxk, hxi⟩ := exists_mem_vertices_of_crossing (P k) (P i) (hux hσk.le) (huy hσk.le)
    (hvx hik.le) (hvy hik.le)
  exact (isVertexDisjoint_iff P).1 hP hik.lt.ne' hxk hxi

end LatticeQuiver

/-- **Determinants of lattice path counts** (Gessel–Viennot). Let `lam` and `mu` be weakly
decreasing and `a` and `b` weakly increasing. The determinant of the matrix
`latticePathCount (lam i - mu j - i + j) (a i - b j)`, whose entry `(i, j)` counts the lattice paths
from `(mu j - j, b j)` to `(lam i - i, a i)`, is the number of vertex-disjoint families of lattice
paths from `(mu i - i, b i)` to `(lam i - i, a i)`, counted as their total weight for unit arrow
weights. -/
theorem det_latticePathCount_eq_disjointWeight {R : Type*} [CommRing R] {n : ℕ}
    {lam mu a b : Fin n → ℤ} (hlam : Antitone lam) (hmu : Antitone mu) (ha : Monotone a)
    (hb : Monotone b) :
    (Matrix.of fun i j : Fin n ↦ (latticePathCount (lam i - mu j - i + j) (a i - b j) : R)).det =
      disjointWeight (fun _ ↦ (1 : R)) (fun i ↦ (⟨mu i - i, b i⟩ : LatticeQuiver))
        fun i ↦ ⟨lam i - i, a i⟩ := by
  have hsub : StrictAnti fun i : Fin n ↦ -(i : ℤ) := fun i k hik ↦ by
    simpa using Fin.val_fin_lt.mpr hik
  rw [← LatticeQuiver.det_pathMatrix_eq_disjointWeight _
    (by simpa only [sub_eq_add_neg] using hmu.add hsub.antitone) hb
    (by simpa only [sub_eq_add_neg] using hlam.add hsub.antitone) ha, ← Matrix.det_transpose]
  -- The entry `(j, i)` of the matrix counts the paths from the `i`-th source to the `j`-th sink.
  congr 1
  ext i j
  rw [Matrix.transpose_apply, Matrix.of_apply, LatticeQuiver.pathMatrix_one_apply,
    show lam j - mu i - j + i = lam j - j - (mu i - i) by ring]

end TauCeti
