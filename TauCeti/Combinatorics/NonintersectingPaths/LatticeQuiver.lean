/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Combinatorics.LatticePath.Quiver
public import TauCeti.Combinatorics.NonintersectingPaths.Basic
import TauCeti.Combinatorics.NonintersectingPaths.Avoiding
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
to `b i` (`TauCeti.LatticeQuiver.det_pathMatrix_eq_disjointWeight_of_monotone`), for any arrow
weights.

With unit weights the entries of the path matrix are the lattice path counts
`TauCeti.latticePathCount` of the coordinate differences
(`TauCeti.LatticeQuiver.pathMatrix_one_apply`). Taking the sources `(μ i - i, b i)` and the sinks
`(λ i - i, a i)` for weakly decreasing `λ`, `μ` and weakly increasing `a`, `b`, both of which move
weakly west and weakly north as `i` grows, and listing them in the reverse order, the determinant
of the matrix `latticePathCount (λ i - μ j - i + j) (a i - b j)` is the number of vertex-disjoint
families of lattice paths from `(μ i - i, b i)` to `(λ i - i, a i)`
(`TauCeti.det_latticePathCount_eq_disjointWeight`). This is the determinant of Krattenthaler's count
of flagged skew tableaux (Theorem 10.13.3), which reads row `i` of a semistandard skew tableau of
shape `λ / μ` with entries in `[b i, a i]` as the heights of the east steps of a path from
`(μ i - i, b i)` to `(λ i - i, a i)`.

The number of lattice paths from `u` to `v` that avoid a finite set `S` of points is the determinant
of the lattice path counts from the points `u`, `S` to the points `v`, `S`
(`TauCeti.LatticeQuiver.card_path_avoiding_eq_det`), a case of
`TauCeti.Quiver.card_path_avoiding_eq_det` for arbitrary quivers.

## References

* I. M. Gessel and X. Viennot, *Binomial determinants, paths, and hook length formulae*, Adv.
  Math. 58 (1985), 300–321.
* C. Krattenthaler, *Lattice path enumeration*, in *Handbook of Enumerative Combinatorics*,
  CRC Press (2015), Section 10.13: Corollary 10.13.2 and Theorem 10.13.3.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press (2012),
  Example 2.7.2.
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
  rw [TauCeti.Quiver.pathMatrix_one_apply, card_path_eq_latticePathCount]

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
  -- A permutation other than the identity has an adjacent inversion `i ⋖ k` with `σ k < σ i`: the
  -- path `P i` then starts weakly south-east of the start of `P k` and ends weakly north-west of
  -- its end.
  obtain ⟨i, k, hik, hσ'⟩ := exists_covBy_inversion_of_not_monotone (f := σ)
    fun h ↦ hσ (Equiv.Perm.eq_one_of_monotone h)
  obtain ⟨w, hw, hw'⟩ := exists_mem_vertices_of_crossing (P i) (P k) (hax hσ'.le) (hay hσ'.le)
    (hbx hik.lt.le) (hby hik.lt.le)
  exact (isVertexDisjoint_iff P).1 hP hik.ne hw hw'

/-- **Counting lattice paths that avoid points** (Stanley). The number of lattice paths from `u` to
`v` through no point of the finite set `S` is the determinant of the matrix of the numbers of
lattice paths from the points `u`, `S` to the points `v`, `S`, indexed by `Option S` with `none` the
index of `u` and of `v`. -/
theorem card_path_avoiding_eq_det {R : Type*} [CommRing R] (u v : LatticeQuiver)
    (S : Finset LatticeQuiver) :
    (Nat.card {p : Path u v // ∀ z ∈ p.vertices, z ∉ S} : R) =
      (Matrix.of fun i j : Option S ↦
        (latticePathCount ((j.elim v (↑) : LatticeQuiver).x - (i.elim u (↑) : LatticeQuiver).x)
          ((j.elim v (↑) : LatticeQuiver).y - (i.elim u (↑) : LatticeQuiver).y) : R)).det := by
  simp only [TauCeti.Quiver.card_path_avoiding_eq_det, card_path_eq_latticePathCount]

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
  have hmu' : Antitone fun i : Fin n ↦ mu i - i := by
    simpa only [sub_eq_add_neg] using hmu.add hsub.antitone
  have hlam' : Antitone fun i : Fin n ↦ lam i - i := by
    simpa only [sub_eq_add_neg] using hlam.add hsub.antitone
  -- Listed in the reverse order `Fin.rev`, the sources and the sinks move weakly east and south.
  have hrev := LatticeQuiver.det_pathMatrix_eq_disjointWeight_of_monotone (fun _ ↦ (1 : R))
    (a := (fun i ↦ (⟨mu i - i, b i⟩ : LatticeQuiver)) ∘ Fin.revPerm)
    (b := (fun i ↦ (⟨lam i - i, a i⟩ : LatticeQuiver)) ∘ Fin.revPerm)
    (hmu'.comp Fin.rev_anti) (hb.comp_antitone Fin.rev_anti)
    (hlam'.comp Fin.rev_anti) (ha.comp_antitone Fin.rev_anti)
  rw [← disjointWeight_comp_equiv _ Fin.revPerm, ← hrev, ← Matrix.det_transpose,
    ← Matrix.det_submatrix_equiv_self Fin.revPerm]
  -- The entry `(j, i)` of the matrix counts the paths from the `i`-th source to the `j`-th sink.
  congr 1
  ext i j
  rw [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.of_apply,
    LatticeQuiver.pathMatrix_one_apply]
  dsimp only [Function.comp_apply]
  rw [show lam (Fin.revPerm j) - mu (Fin.revPerm i) - (Fin.revPerm j : ℕ) + (Fin.revPerm i : ℕ) =
    lam (Fin.revPerm j) - (Fin.revPerm j : ℕ) - (mu (Fin.revPerm i) - (Fin.revPerm i : ℕ)) by ring]

end TauCeti
