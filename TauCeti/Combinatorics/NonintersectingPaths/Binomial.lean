/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import TauCeti.Combinatorics.LatticePath.Quiver
public import TauCeti.Combinatorics.NonintersectingPaths.Basic
import TauCeti.Combinatorics.NonintersectingPaths.Lattice
import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# Binomial determinants and nonintersecting lattice paths

In the north-east lattice quiver `TauCeti.LatticeQuiver`, the paths from `(0, -a)` to `(b, -b)`
take `b` east and `a - b` north steps, so there are `a.choose b` of them. Take weakly increasing
`r` and `c`, sources `(0, -r i)` and sinks `(c j, -c j)`. Listed in the reverse order, the
sources and the sinks move weakly north-west, so only the identity permutation admits
vertex-disjoint families (`TauCeti.LatticeQuiver.det_pathMatrix_eq_disjointWeight`), and the
Lindström–Gessel–Viennot lemma identifies the binomial determinant `det (C(r i, c j))` with the
number of vertex-disjoint families from `(0, -r i)` to `(c i, -c i)`
(`TauCeti.det_choose_eq_disjointWeight`). In particular every minor of the Pascal
matrix `(C(i, j))_{i, j ∈ ℕ}` is nonnegative (`TauCeti.isTotallyNonneg_choose`).

The determinant vanishes as soon as `r i < c i` for some `i`, because there is then no path at
all from `(0, -r i)` to `(c i, -c i)` (`TauCeti.det_choose_eq_zero_of_lt`). For strictly
increasing `r` and `c` with `c i ≤ r i` for every `i`, the hooks running east from `(0, -r i)` to
`(c i, -r i)` and then north to `(c i, -c i)` are pairwise disjoint, so the determinant is
positive; hence `det (C(r i, c j))` is positive exactly when `c i ≤ r i` for every `i`
(`TauCeti.det_choose_pos_iff`).

## References

* B. Lindström, *On the vector representations of induced matroids*, Bull. London Math. Soc. 5
  (1973), 85–90.
* I. M. Gessel and X. Viennot, *Binomial determinants, paths, and hook length formulae*, Adv.
  Math. 58 (1985), 300–321.
* C. Krattenthaler, *Lattice path enumeration*, in *Handbook of Enumerative Combinatorics*,
  CRC Press (2015), Section 10.13.
-/

public section

namespace TauCeti

open _root_.Quiver TauCeti.Quiver

/-- **Binomial determinants count nonintersecting lattice paths** (Lindström, Gessel–Viennot).
For weakly increasing `r` and `c`, the determinant of the matrix `(C(r i, c j))` is the number of
vertex-disjoint families of north-east lattice paths whose `i`-th path runs from `(0, -r i)` to
`(c i, -c i)`, counted as their total weight for unit arrow weights. -/
theorem det_choose_eq_disjointWeight {n : ℕ} {r c : Fin n → ℕ} (hr : Monotone r)
    (hc : Monotone c) :
    (Matrix.of fun i j ↦ ((r i).choose (c j) : ℤ)).det =
      disjointWeight (fun _ ↦ (1 : ℤ)) (fun i ↦ (⟨0, -r i⟩ : LatticeQuiver))
        fun j ↦ ⟨c j, -c j⟩ := by
  -- A path from `(0, -a)` to `(b, -b)` takes `b` east and `a - b` north steps.
  have hM : (Matrix.of fun i j ↦ ((r i).choose (c j) : ℤ)) =
      pathMatrix (fun _ ↦ (1 : ℤ)) (fun i ↦ (⟨0, -r i⟩ : LatticeQuiver)) fun j ↦ ⟨c j, -c j⟩ := by
    ext i j
    rw [LatticeQuiver.pathMatrix_one_apply, Matrix.of_apply]
    dsimp only
    rcases le_or_gt (c j) (r i) with h | h
    · rw [sub_zero, show -(c j : ℤ) - -(r i) = (r i - c j : ℕ) by omega, latticePathCount_natCast,
        Nat.add_sub_cancel' h]
    · rw [Nat.choose_eq_zero_of_lt h, latticePathCount_of_neg_right _ (by omega), Nat.cast_zero]
  -- Listed in the reverse order `Fin.rev`, the sources and the sinks move weakly north-west.
  have hr' : Antitone (r ∘ Fin.revPerm) := hr.comp_antitone Fin.rev_anti
  have hc' : Antitone (c ∘ Fin.revPerm) := hc.comp_antitone Fin.rev_anti
  have hrev := LatticeQuiver.det_pathMatrix_eq_disjointWeight (fun _ ↦ (1 : ℤ))
    (u := (fun i ↦ (⟨0, -r i⟩ : LatticeQuiver)) ∘ Fin.revPerm)
    (v := (fun j ↦ ⟨c j, -c j⟩) ∘ Fin.revPerm) antitone_const
    (fun i k hik ↦ neg_le_neg (Nat.cast_le.mpr (hr' hik))) (fun i k hik ↦ Nat.cast_le.mpr (hc' hik))
    (fun i k hik ↦ neg_le_neg (Nat.cast_le.mpr (hc' hik)))
  rw [hM, ← Matrix.det_submatrix_equiv_self Fin.revPerm,
    ← disjointWeight_comp_equiv _ Fin.revPerm, ← hrev]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, pathMatrix_apply, Function.comp_apply]

/-- For weakly increasing `r` and `c`, the binomial determinant `det (C(r i, c j))` vanishes as
soon as `r i < c i` for some `i`. -/
theorem det_choose_eq_zero_of_lt {n : ℕ} {r c : Fin n → ℕ} (hr : Monotone r) (hc : Monotone c)
    {i : Fin n} (hi : r i < c i) :
    (Matrix.of fun i j ↦ ((r i).choose (c j) : ℤ)).det = 0 := by
  have := LatticeQuiver.isEmpty_path (u := ⟨0, -r i⟩) (v := ⟨c i, -c i⟩) (.inr (by simpa))
  have : IsEmpty {P : ∀ k, Path (⟨0, -r k⟩ : LatticeQuiver) ⟨c k, -c k⟩ // IsVertexDisjoint P} :=
    ⟨fun P ↦ isEmptyElim (P.val i)⟩
  rw [det_choose_eq_disjointWeight hr hc, disjointWeight_def, finsum_of_isEmpty]

/-- **Positive binomial determinants** (Gessel–Viennot). For strictly increasing `r` and `c`, the
binomial determinant `det (C(r i, c j))` is positive exactly when `c i ≤ r i` for every `i`. -/
theorem det_choose_pos_iff {n : ℕ} {r c : Fin n → ℕ} (hr : StrictMono r) (hc : StrictMono c) :
    0 < (Matrix.of fun i j ↦ ((r i).choose (c j) : ℤ)).det ↔ ∀ i, c i ≤ r i := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hi
    exact h.ne' (det_choose_eq_zero_of_lt hr.monotone hc.monotone hi)
  -- The hooks from `(0, -r i)` east to `(c i, -r i)` and north to `(c i, -c i)` are disjoint: for
  -- `i < k` the row of the `k`-th hook lies below the `i`-th hook and its column to the right.
  choose P hP using fun i ↦ LatticeQuiver.exists_path_hook (u := ⟨0, -r i⟩) (v := ⟨c i, -c i⟩)
    (by simp) (by simpa using h i)
  have hd : IsVertexDisjoint P := (isVertexDisjoint_iff P).2 fun i k hik w hwi hwk ↦ by
    have := hP i w hwi
    have := hP k w hwk
    dsimp only at *
    rcases hik.lt_or_gt with hik | hik <;> have := hr hik <;> have := hc hik <;> omega
  rw [det_choose_eq_disjointWeight hr.monotone hc.monotone, disjointWeight_def]
  exact finsum_pos (fun _ ↦ by simp) ⟨⟨P, hd⟩, by simp⟩ (Set.toFinite _)

/-- **The Pascal matrix is totally nonnegative** (Lindström, Gessel–Viennot): every minor of
`(C(i, j))_{i, j ∈ ℕ}` with strictly increasing rows and columns has nonnegative determinant. -/
theorem isTotallyNonneg_choose :
    (Matrix.of fun i j : ℕ ↦ (i.choose j : ℤ)).IsTotallyNonneg := by
  intro n r c hr hc
  have hM : (Matrix.of fun i j : ℕ ↦ (i.choose j : ℤ)).submatrix r c =
      Matrix.of fun i j ↦ ((r i).choose (c j) : ℤ) := by
    ext
    simp
  rw [hM, det_choose_eq_disjointWeight hr.monotone hc.monotone, disjointWeight_def]
  exact finsum_nonneg fun P ↦ by simp

end TauCeti
