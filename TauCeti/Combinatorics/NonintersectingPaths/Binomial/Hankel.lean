/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Combinatorics.LatticePath.Quiver
import TauCeti.Combinatorics.NonintersectingPaths.LatticeQuiver
import TauCeti.Combinatorics.Quiver.Path.Weight
import TauCeti.GroupTheory.Perm.Inversion

/-!
# A binomial Hankel determinant

For natural numbers `q ≤ a` and `q ≤ b`, put `N = a + b - 2q`. The `(q + 1) × (q + 1)` Hankel
matrix `A = (C(N, a - i - j))_{0 ≤ i, j ≤ q}` (with `C(N, m) = 0` for `m < 0`) appears in the
proof of the hard Lefschetz property and the Hodge–Riemann relations for the truncated
polynomial ring `ℝ[x, y] / (x^(a+1), y^(b+1))`. We prove that `(-1)^(q(q+1)/2) det A > 0`.

Reversing the rows gives a Toeplitz matrix `(C(N, m + i - j))_{i, j}` with `m = a - q`. For any
`n` and `m ≤ N`, the `(i, j)` entry of the `n × n` matrix `(C(N, m + i - j))_{i, j}` counts the
north-east lattice paths from `(i, -i)` to `(N - m + j, m - j)`. Sources and sinks both move
weakly east and weakly south as the index grows, so the Lindström–Gessel–Viennot lemma for
lattice paths `TauCeti.LatticeQuiver.det_pathMatrix_eq_disjointWeight_of_monotone` makes the
determinant the number of vertex-disjoint families from `(i, -i)` to `(N - m + i, m - i)`. The
east-then-north hooks (`TauCeti.LatticeQuiver.exists_path_hook`) form such a family, so the
determinant is positive.

## Main results

* `TauCeti.det_choose_toeplitz_pos`: `det (C(N, m + i - j)) > 0` for `m ≤ N`.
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

/-- The number of lattice paths from `(i, -i)` to `(N - m + j, m - j)` is `C(N, m + i - j)`, and
zero when `m + i < j`. -/
private theorem finsum_weight_one_path_toeplitz (N m i j : ℕ) :
    ∑ᶠ p : Path (⟨i, -i⟩ : LatticeQuiver) ⟨(N : ℤ) - m + j, (m : ℤ) - j⟩,
        p.weight (fun _ ↦ (1 : ℤ)) =
      if j ≤ m + i then (N.choose (m + i - j) : ℤ) else 0 := by
  simp only [Path.weight_const, one_pow, finsum_const, nsmul_one]
  split_ifs with h
  · rcases le_or_gt (m + i) (N + j) with h' | h'
    · rw [LatticeQuiver.card_path _ _ (N + j - (m + i)) (m + i - j) (by dsimp only; omega)
        (by dsimp only; omega), Nat.choose_symm_add]
      congr 2
      omega
    · have := LatticeQuiver.isEmpty_path (u := ⟨i, -i⟩)
        (v := ⟨(N : ℤ) - m + j, (m : ℤ) - j⟩) (.inl (by dsimp only; omega))
      rw [Nat.card_of_isEmpty, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · have := LatticeQuiver.isEmpty_path (u := ⟨i, -i⟩)
      (v := ⟨(N : ℤ) - m + j, (m : ℤ) - j⟩) (.inr (by dsimp only; omega))
    simp

/-- **A binomial Toeplitz determinant is positive.** For `m ≤ N`, the `n × n` matrix
`(C(N, m + i - j))_{i, j}`, with entries zero when `m + i < j`, has positive determinant: it
counts the vertex-disjoint families of lattice paths from `(i, -i)` to `(N - m + i, m - i)`, among
them the east-then-north hooks. -/
theorem det_choose_toeplitz_pos {n m N : ℕ} (h : m ≤ N) :
    0 < (Matrix.of fun i j : Fin n ↦
      if (j : ℕ) ≤ m + i then (N.choose (m + i - j) : ℤ) else 0).det := by
  classical
  set src : Fin n → LatticeQuiver := fun i ↦ ⟨i, -i⟩
  set snk : Fin n → LatticeQuiver := fun j ↦ ⟨(N : ℤ) - m + j, (m : ℤ) - j⟩
  have hM : (Matrix.of fun i j : Fin n ↦
      if (j : ℕ) ≤ m + i then (N.choose (m + i - j) : ℤ) else 0) =
      pathMatrix (fun _ ↦ (1 : ℤ)) src snk :=
    Matrix.ext fun i j ↦ by
      rw [pathMatrix_apply, finsum_weight_one_path_toeplitz, Matrix.of_apply]
  -- Sources and sinks move weakly east and weakly south as the index grows.
  have hle (i k : Fin n) (hik : i ≤ k) : (i : ℤ) ≤ k := by exact_mod_cast hik
  rw [hM, LatticeQuiver.det_pathMatrix_eq_disjointWeight_of_monotone _
    (fun i k hik ↦ by have := hle i k hik; simp only [src]; omega)
    (fun i k hik ↦ by have := hle i k hik; simp only [src]; omega)
    (fun i k hik ↦ by have := hle i k hik; simp only [snk]; omega)
    (fun i k hik ↦ by have := hle i k hik; simp only [snk]; omega)]
  -- The east-then-north hooks form a vertex-disjoint family.
  have hP (i : Fin n) := LatticeQuiver.exists_path_hook (u := src i) (v := snk i)
    (by simp [src, snk]; omega) (by simp [src, snk])
  choose P hP using hP
  have hdisj : IsVertexDisjoint P := (isVertexDisjoint_iff P).2 fun i k hik w hwi hwk ↦ by
    have := hP i w hwi
    have := hP k w hwk
    simp only [src, snk] at *
    have := Fin.val_injective.ne hik
    omega
  have : Nonempty {P : ∀ i, Path (src i) (snk i) // IsVertexDisjoint P} := ⟨⟨P, hdisj⟩⟩
  rw [disjointWeight_def]
  simp only [Path.weight_const, one_pow, Finset.prod_const_one, finsum_const, nsmul_one]
  exact_mod_cast Nat.card_pos

/-- **The sign of a binomial Hankel determinant** (Adiprasito–Huh–Katz, Lemma 7.8). For
`q ≤ a` and `q ≤ b`, the `(q + 1) × (q + 1)` Hankel matrix `(C(a + b - 2q, a - i - j))_{i, j}`,
with entries zero when `a < i + j`, has a nonzero determinant of sign `(-1)^(q(q+1)/2)`. -/
theorem det_choose_hankel_sign {a b q : ℕ} (hqa : q ≤ a) (hqb : q ≤ b) :
    0 < (-1) ^ (q * (q + 1) / 2) * (Matrix.of fun i j : Fin (q + 1) ↦
      if (i : ℕ) + j ≤ a then ((a + b - 2 * q).choose (a - i - j) : ℤ) else 0).det := by
  -- Reversing the rows gives the Toeplitz matrix of `det_choose_toeplitz_pos` with `m = a - q`.
  have hM : (Matrix.of fun i j : Fin (q + 1) ↦
      if (i : ℕ) + j ≤ a then ((a + b - 2 * q).choose (a - i - j) : ℤ) else 0) =
      (Matrix.of fun i j : Fin (q + 1) ↦ if (j : ℕ) ≤ a - q + i then
        ((a + b - 2 * q).choose (a - q + i - j) : ℤ) else 0).submatrix Fin.revPerm id := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Fin.revPerm_apply, Fin.val_rev, id]
    have := i.isLt
    rw [show a - q + (q + 1 - (i + 1)) - j = a - i - j by omega]
    exact if_congr (by omega) rfl rfl
  -- The sign of the row reversal is `(-1) ^ (q * (q + 1) / 2)`, which cancels the prefactor.
  rw [hM, Matrix.det_permute, Fin.sign_revPerm, Nat.choose_two_right, Nat.add_sub_cancel,
    Nat.mul_comm (q + 1)]
  push_cast
  rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
  exact det_choose_toeplitz_pos (by omega)

end TauCeti
