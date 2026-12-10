/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import TauCeti.Combinatorics.LatticePath.Quiver
public import TauCeti.Combinatorics.NonintersectingPaths.Basic
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Combinatorics.NonintersectingPaths.LindstromGesselViennot
import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# Binomial determinants and nonintersecting lattice paths

In the north-east lattice quiver `TauCeti.LatticeQuiver`, the paths from `(0, -a)` to `(b, -b)`
take `b` east and `a - b` north steps, so there are `a.choose b` of them. Take weakly increasing
`r` and `c`, sources `(0, -r i)` and sinks `(c j, -c j)`. A path from a lower source to a sink
further north-west meets every path from a higher source to a sink further south-east
(`TauCeti.LatticeQuiver.exists_mem_vertices_of_crossing`), so only the identity permutation
admits vertex-disjoint families, and the Lindström–Gessel–Viennot lemma
`TauCeti.Quiver.det_pathMatrix_eq_disjointWeight` identifies the binomial determinant
`det (C(r i, c j))` with the number of vertex-disjoint families from `(0, -r i)` to
`(c i, -c i)` (`TauCeti.det_choose_eq_disjointWeight`). In particular every minor of the Pascal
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

/-- The total unit weight of the lattice paths from `(0, -a)` to `(b, -b)` is `a.choose b`. -/
private theorem finsum_weight_one_path (a b : ℕ) :
    ∑ᶠ p : Path (⟨0, -a⟩ : LatticeQuiver) ⟨b, -b⟩, p.weight (fun _ ↦ (1 : ℤ)) =
      (a.choose b : ℤ) := by
  simp only [Path.weight_const, one_pow]
  let := Fintype.ofFinite (Path (⟨0, -a⟩ : LatticeQuiver) ⟨b, -b⟩)
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_one,
    ← Nat.card_eq_fintype_card]
  norm_cast
  rcases le_or_gt b a with h | h
  · rw [LatticeQuiver.card_path _ _ b (a - b) (by simp) (by simp; omega), Nat.add_sub_cancel' h]
  · have := LatticeQuiver.isEmpty_path (u := ⟨0, -a⟩) (v := ⟨b, -b⟩) (.inr (by simp; omega))
    rw [Nat.card_of_isEmpty, Nat.choose_eq_zero_of_lt h]

/-- **Binomial determinants count nonintersecting lattice paths** (Lindström, Gessel–Viennot).
For weakly increasing `r` and `c`, the determinant of the matrix `(C(r i, c j))` is the number of
vertex-disjoint families of north-east lattice paths whose `i`-th path runs from `(0, -r i)` to
`(c i, -c i)`, counted as their total weight for unit arrow weights. -/
theorem det_choose_eq_disjointWeight {n : ℕ} {r c : Fin n → ℕ} (hr : Monotone r)
    (hc : Monotone c) :
    (Matrix.of fun i j ↦ ((r i).choose (c j) : ℤ)).det =
      disjointWeight (fun _ ↦ (1 : ℤ)) (fun i ↦ (⟨0, -r i⟩ : LatticeQuiver))
        fun j ↦ ⟨c j, -c j⟩ := by
  have hM : (Matrix.of fun i j ↦ ((r i).choose (c j) : ℤ)) =
      pathMatrix (fun _ ↦ (1 : ℤ)) (fun i ↦ (⟨0, -r i⟩ : LatticeQuiver)) fun j ↦ ⟨c j, -c j⟩ :=
    Matrix.ext fun i j ↦ by rw [pathMatrix_apply, finsum_weight_one_path, Matrix.of_apply]
  rw [hM]
  refine det_pathMatrix_eq_disjointWeight _ _ _ fun σ hσ P hP ↦ ?_
  -- A permutation other than the identity has an inversion `i < k` with `σ k < σ i`: the path
  -- `P i` then starts below the path `P k` on the vertical axis and ends to its left.
  obtain ⟨i, k, hik, hσ'⟩ : ∃ i k, i < k ∧ σ k < σ i := by
    by_contra! H
    exact hσ ((Equiv.Perm.monotone_iff σ).mp (monotone_iff_forall_lt.mpr H))
  obtain ⟨w, hw, hw'⟩ := LatticeQuiver.exists_mem_vertices_of_crossing (P i) (P k) le_rfl
    (by simpa using hr hσ'.le) (by simpa using hc hik.le) (by simpa using hc hik.le)
  exact (isVertexDisjoint_iff P).1 hP hik.ne hw hw'

/-- If `r i < c i` for some `i`, there is no lattice path from `(0, -r i)` to `(c i, -c i)`, so no
family of paths from the sources `(0, -r i)` to the sinks `(c i, -c i)`, and the binomial
determinant `det (C(r i, c j))` vanishes. -/
theorem det_choose_eq_zero_of_lt {n : ℕ} {r c : Fin n → ℕ} (hr : Monotone r) (hc : Monotone c)
    {i : Fin n} (hi : r i < c i) :
    (Matrix.of fun i j ↦ ((r i).choose (c j) : ℤ)).det = 0 := by
  have := LatticeQuiver.isEmpty_path (u := ⟨0, -r i⟩) (v := ⟨c i, -c i⟩) (.inr (by simpa))
  have : IsEmpty {P : ∀ k, Path (⟨0, -r k⟩ : LatticeQuiver) ⟨c k, -c k⟩ // IsVertexDisjoint P} :=
    ⟨fun P ↦ isEmptyElim (P.val i)⟩
  rw [det_choose_eq_disjointWeight hr hc, disjointWeight_def, finsum_of_isEmpty]

/-- The hook from `u` to a point `v` weakly north-east of it: a path running east along the row of
`u` and then north along the column of `v`. Each of its vertices lies weakly west of `v`, between
the rows of `u` and `v`, and on the row of `u` or on the column of `v`. -/
private theorem exists_path_hook {u v : LatticeQuiver} (hx : u.x ≤ v.x) (hy : u.y ≤ v.y) :
    ∃ p : Path u v, ∀ w ∈ p.vertices,
      w.x ≤ v.x ∧ u.y ≤ w.y ∧ w.y ≤ v.y ∧ (w.x = v.x ∨ w.y = u.y) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = v.x - u.x + (v.y - u.y) := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  induction n generalizing v with
  | zero =>
    obtain rfl : v = u := LatticeQuiver.ext (by omega) (by omega)
    exact ⟨.nil, by simp⟩
  | succ n ih =>
    -- The last step is north while the column of `v` is still above the row of `u`, and east
    -- once it has reached that row.
    rcases hy.lt_or_eq with hy' | hy'
    · obtain ⟨p, hp⟩ := ih (v := ⟨v.x, v.y - 1⟩) hx (by dsimp only; omega) (by dsimp only; omega)
      refine ⟨p.cons ⟨by dsimp only; omega⟩, fun w hw ↦ ?_⟩
      rcases (Path.mem_vertices_cons _ _).1 hw with hw | rfl
      · have := hp w hw
        dsimp only at this
        omega
      · omega
    · obtain ⟨p, hp⟩ := ih (v := ⟨v.x - 1, v.y⟩) (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)
      refine ⟨p.cons ⟨by dsimp only; omega⟩, fun w hw ↦ ?_⟩
      rcases (Path.mem_vertices_cons _ _).1 hw with hw | rfl
      · have := hp w hw
        dsimp only at this
        omega
      · omega

/-- **Positive binomial determinants** (Gessel–Viennot). For strictly increasing `r` and `c`, the
binomial determinant `det (C(r i, c j))` is positive exactly when `c i ≤ r i` for every `i`. -/
theorem det_choose_pos_iff {n : ℕ} {r c : Fin n → ℕ} (hr : StrictMono r) (hc : StrictMono c) :
    0 < (Matrix.of fun i j ↦ ((r i).choose (c j) : ℤ)).det ↔ ∀ i, c i ≤ r i := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hi
    exact h.ne' (det_choose_eq_zero_of_lt hr.monotone hc.monotone hi)
  -- The hooks from `(0, -r i)` east to `(c i, -r i)` and north to `(c i, -c i)` are disjoint: for
  -- `i < k` the row of the `k`-th hook lies below the `i`-th hook and its column to the right.
  choose P hP using fun i ↦ exists_path_hook (u := ⟨0, -r i⟩) (v := ⟨c i, -c i⟩)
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
