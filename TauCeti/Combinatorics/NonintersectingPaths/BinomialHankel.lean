/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Combinatorics.LatticePath.Quiver
public import TauCeti.Combinatorics.NonintersectingPaths.Basic
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Combinatorics.NonintersectingPaths.LindstromGesselViennot
import TauCeti.Combinatorics.Quiver.Path.Weight
import TauCeti.Combinatorics.Quiver.Vertices
import TauCeti.GroupTheory.Perm.Inversion

/-!
# A binomial Hankel determinant

For natural numbers `q ≤ a` and `q ≤ b`, put `N = a + b - 2q`. The `(q + 1) × (q + 1)` Hankel
matrix `A = (C(N, a - i - j))_{0 ≤ i, j ≤ q}` (with `C(N, m) = 0` for `m < 0`) appears in the
proof of the hard Lefschetz property and the Hodge–Riemann relations for the truncated
polynomial ring `ℝ[x, y] / (x^(a+1), y^(b+1))`. We prove that `(-1)^(q(q+1)/2) det A > 0`.

Reversing the rows gives the Toeplitz matrix `B = (C(N, a - q + i - j))_{i, j}`, whose `(i, j)`
entry counts the north-east lattice paths from `(i, -i)` to `(b - q + j, a - q - j)`. A path from
a source to a sink of smaller index crosses every path from a source to a sink of larger index
(`TauCeti.LatticeQuiver.exists_mem_vertices_of_crossing`), so only the identity permutation
admits vertex-disjoint families and the Lindström–Gessel–Viennot lemma
`TauCeti.Quiver.det_pathMatrix_eq_disjointWeight` makes `det B` the number of vertex-disjoint
families from `(i, -i)` to `(b - q + i, a - q - i)`. The east-then-north hooks
(`TauCeti.LatticeQuiver.exists_path_hook`) form such a family, so `det B > 0`.

## Main results

* `TauCeti.LatticeQuiver.exists_path_hook`: a path that runs east and then north.
* `TauCeti.det_choose_toeplitz_pos`: `det (C(N, a - q + i - j)) > 0`.
* `TauCeti.det_choose_hankel_sign`: `(-1)^(q(q+1)/2) det (C(N, a - i - j)) > 0`.

## References

* K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math.
  188 (2018), 381–452, Lemma 7.8.
* I. M. Gessel and X. Viennot, *Binomial determinants, paths, and hook length formulae*, Adv.
  Math. 58 (1985), 300–321.
-/

public section

namespace TauCeti

open _root_.Quiver TauCeti.Quiver

namespace LatticeQuiver

variable {u v : LatticeQuiver}

/-- **The east-then-north hook.** If `v` is weakly north-east of `u`, some path from `u` to `v`
has all its vertices on the horizontal segment from `u` to `⟨v.x, u.y⟩` or on the vertical
segment from `⟨v.x, u.y⟩` to `v`. -/
theorem exists_path_hook (hx : u.x ≤ v.x) (hy : u.y ≤ v.y) :
    ∃ p : Path u v, ∀ w ∈ p.vertices,
      w.y = u.y ∧ u.x ≤ w.x ∧ w.x ≤ v.x ∨ w.x = v.x ∧ u.y ≤ w.y ∧ w.y ≤ v.y := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v.x + v.y = u.x + u.y + n :=
    ⟨(v.x + v.y - u.x - u.y).toNat, by omega⟩
  induction n generalizing v with
  | zero =>
    obtain rfl : v = u := LatticeQuiver.ext (by omega) (by omega)
    exact ⟨.nil, by simp⟩
  | succ n ih =>
    by_cases hy' : u.y < v.y
    · -- The last step is a north step.
      obtain ⟨p, hp⟩ := ih (v := ⟨v.x, v.y - 1⟩) hx (by dsimp only; omega) (by dsimp only; omega)
      refine ⟨p.cons ⟨by dsimp only; omega⟩, fun w hw ↦ ?_⟩
      simp only [Path.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hw
      rcases hw with hw | rfl
      · have := hp w hw
        dsimp only at this
        omega
      · omega
    · -- Otherwise `v` lies east of `u` on the same row, and the last step is an east step.
      obtain ⟨p, hp⟩ := ih (v := ⟨v.x - 1, v.y⟩) (by dsimp only; omega) hy (by dsimp only; omega)
      refine ⟨p.cons ⟨by dsimp only; omega⟩, fun w hw ↦ ?_⟩
      simp only [Path.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hw
      rcases hw with hw | rfl
      · have := hp w hw
        dsimp only at this
        omega
      · omega

end LatticeQuiver

variable {a b q : ℕ}

/-- The number of lattice paths from `(i, -i)` to `(b - q + j, a - q - j)` is
`C(a + b - 2q, a - q + i - j)`, and zero when `a - q + i < j`. -/
private theorem finsum_weight_one_path_toeplitz (hqa : q ≤ a) (hqb : q ≤ b) (i j : ℕ) :
    ∑ᶠ p : Path (⟨i, -i⟩ : LatticeQuiver) ⟨(b : ℤ) - q + j, (a : ℤ) - q - j⟩,
        p.weight (fun _ ↦ (1 : ℤ)) =
      if j ≤ a - q + i then ((a + b - 2 * q).choose (a - q + i - j) : ℤ) else 0 := by
  simp only [Path.weight_const, one_pow]
  let := Fintype.ofFinite (Path (⟨i, -i⟩ : LatticeQuiver) ⟨(b : ℤ) - q + j, (a : ℤ) - q - j⟩)
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_one,
    ← Nat.card_eq_fintype_card]
  split_ifs with h
  · rcases le_or_gt i (b - q + j) with h' | h'
    · rw [LatticeQuiver.card_path _ _ (b - q + j - i) (a - q + i - j) (by dsimp only; omega)
        (by dsimp only; omega), Nat.choose_symm_add]
      congr 2
      omega
    · have := LatticeQuiver.isEmpty_path (u := ⟨i, -i⟩)
        (v := ⟨(b : ℤ) - q + j, (a : ℤ) - q - j⟩) (.inl (by dsimp only; omega))
      rw [Nat.card_of_isEmpty, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · have := LatticeQuiver.isEmpty_path (u := ⟨i, -i⟩)
      (v := ⟨(b : ℤ) - q + j, (a : ℤ) - q - j⟩) (.inr (by dsimp only; omega))
    simp

/-- **A binomial Toeplitz determinant is positive.** For `q ≤ a` and `q ≤ b`, the
`(q + 1) × (q + 1)` matrix `(C(a + b - 2q, a - q + i - j))_{i, j}`, with entries zero when
`a - q + i < j`, has positive determinant: it counts the vertex-disjoint families of lattice
paths from `(i, -i)` to `(b - q + i, a - q - i)`, among them the east-then-north hooks. -/
theorem det_choose_toeplitz_pos (hqa : q ≤ a) (hqb : q ≤ b) :
    0 < (Matrix.of fun i j : Fin (q + 1) ↦
      if (j : ℕ) ≤ a - q + i then ((a + b - 2 * q).choose (a - q + i - j) : ℤ) else 0).det := by
  classical
  set src : Fin (q + 1) → LatticeQuiver := fun i ↦ ⟨i, -i⟩
  set snk : Fin (q + 1) → LatticeQuiver := fun j ↦ ⟨(b : ℤ) - q + j, (a : ℤ) - q - j⟩
  have hM : (Matrix.of fun i j : Fin (q + 1) ↦
      if (j : ℕ) ≤ a - q + i then ((a + b - 2 * q).choose (a - q + i - j) : ℤ) else 0) =
      pathMatrix (fun _ ↦ (1 : ℤ)) src snk :=
    Matrix.ext fun i j ↦ by
      rw [pathMatrix_apply, finsum_weight_one_path_toeplitz hqa hqb, Matrix.of_apply]
  rw [hM, det_pathMatrix_eq_disjointWeight _ _ _ fun σ hσ P hP ↦ ?_]
  · -- The east-then-north hooks form a vertex-disjoint family.
    have hP (i : Fin (q + 1)) := LatticeQuiver.exists_path_hook (u := src i) (v := snk i)
      (by simp [src, snk]; omega) (by simp [src, snk]; omega)
    choose P hP using hP
    have hdisj : IsVertexDisjoint P := (isVertexDisjoint_iff P).2 fun i k hik w hwi hwk ↦ by
      have := hP i w hwi
      have := hP k w hwk
      simp only [src, snk] at *
      have := Fin.val_injective.ne hik
      omega
    rw [disjointWeight_def]
    simp only [Path.weight_const, one_pow, Finset.prod_const_one]
    let := Fintype.ofFinite {P : ∀ i, Path (src i) (snk i) // IsVertexDisjoint P}
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_one]
    have : Nonempty {P : ∀ i, Path (src i) (snk i) // IsVertexDisjoint P} := ⟨⟨P, hdisj⟩⟩
    exact_mod_cast Fintype.card_pos
  -- A permutation other than the identity has an inversion `i < k` with `σ k < σ i`: the path
  -- `P i` then starts south-east of the start of `P k` and ends north-west of its end.
  obtain ⟨i, k, hik, hσ'⟩ : ∃ i k, i < k ∧ σ k < σ i := by
    by_contra! H
    exact hσ ((Equiv.Perm.monotone_iff σ).mp (monotone_iff_forall_lt.mpr H))
  obtain ⟨w, hw, hw'⟩ := LatticeQuiver.exists_mem_vertices_of_crossing (P i) (P k)
    (by simp [src]; omega) (by simp [src]; omega) (by simp [snk]; omega) (by simp [snk]; omega)
  exact (isVertexDisjoint_iff P).1 hP hik.ne hw hw'

/-- **The sign of a binomial Hankel determinant** (Adiprasito–Huh–Katz, Lemma 7.8). For
`q ≤ a` and `q ≤ b`, the `(q + 1) × (q + 1)` Hankel matrix `(C(a + b - 2q, a - i - j))_{i, j}`,
with entries zero when `a < i + j`, has a nonzero determinant of sign `(-1)^(q(q+1)/2)`. -/
theorem det_choose_hankel_sign (hqa : q ≤ a) (hqb : q ≤ b) :
    0 < (-1) ^ (q * (q + 1) / 2) * (Matrix.of fun i j : Fin (q + 1) ↦
      if (i : ℕ) + j ≤ a then ((a + b - 2 * q).choose (a - i - j) : ℤ) else 0).det := by
  -- Reversing the rows gives the Toeplitz matrix of `det_choose_toeplitz_pos`.
  have hM : (Matrix.of fun i j : Fin (q + 1) ↦
      if (i : ℕ) + j ≤ a then ((a + b - 2 * q).choose (a - i - j) : ℤ) else 0) =
      (Matrix.of fun i j : Fin (q + 1) ↦ if (j : ℕ) ≤ a - q + i then
        ((a + b - 2 * q).choose (a - q + i - j) : ℤ) else 0).submatrix Fin.revPerm id := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Fin.revPerm_apply, Fin.val_rev, id]
    have := i.isLt
    rw [show a - q + (q + 1 - (i + 1)) - j = a - i - j by omega]
    exact if_congr (by omega) rfl rfl
  rw [hM, Matrix.det_permute, Fin.sign_revPerm, Nat.choose_two_right, Nat.add_sub_cancel,
    mul_comm (q + 1)]
  push_cast
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  exact det_choose_toeplitz_pos hqa hqb

end TauCeti
