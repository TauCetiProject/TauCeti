/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.LinearAlgebra.Matrix.PackedMatrix
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linear independence certified by packed matrices modulo a prime

Let `x i` be finitely many vectors with natural coordinates. If, for some prime `p`, the square
matrix formed by the coordinates of the `x i` in some columns has a left inverse modulo `p`, then
the `x i` are linearly independent over every field of characteristic zero. This file records this
for a left inverse given by a packed matrix (`TauCeti.PackedMatrix`), so that the identity between
the inverse and the square matrix is checked by `decide +kernel`; the inverse itself can be found
by the unverified row reduction `TauCeti.InverseCertificate.compute`.

The proof passes through the integer matrix of coordinates: its square submatrix is invertible
modulo `p`, so it has a nonzero determinant, and the integer matrix has full row rank over every
field of characteristic zero (`Matrix.le_rank_map_intCast_of_isUnit_submatrix`).

## Main results

* `TauCeti.PackedMatrix.linearIndependent_of_mul_eq_one`: vectors with natural coordinates whose
  square submatrix has a packed left inverse modulo a prime are linearly independent over every
  field of characteristic zero.
-/

public section

namespace TauCeti

namespace PackedMatrix

/-- **Linear independence from a packed inverse modulo a prime.** Let `x i j` be the coordinates of
`t` vectors of `ℕⁿ` and `c` a choice of `t` of the `n` coordinates. If the square matrix
`(x i (c k))` has a left inverse modulo the prime `p`, then the vectors `(x i j)ⱼ` are linearly
independent over every field of characteristic zero. -/
theorem linearIndependent_of_mul_eq_one {K : Type*} [Field K] [CharZero K] (p : ℕ) [Fact p.Prime]
    {t n : ℕ} (x : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (hc : ∀ k < t, c k < n) {B : PackedMatrix p t}
    (h : B * ofFn p t (fun i k ↦ x i (c k)) = 1) :
    LinearIndependent K fun (i : Fin t) (j : Fin n) ↦ (x i j : K) := by
  let A : Matrix (Fin t) (Fin n) ℤ := Matrix.of fun i j ↦ (x i j : ℤ)
  have hu := isUnit_toMatrix_of_mul_eq_one (R := ZMod p) h
  have hA : toMatrix (ZMod p) (ofFn p t fun i k ↦ x i (c k)) =
      (A.map (Int.castRingHom (ZMod p))).submatrix id fun k : Fin t ↦ ⟨c k, hc k k.isLt⟩ := by
    ext i k
    simp [A]
  rw [hA] at hu
  -- The coordinate matrix has rank at least `t` over `K`, hence exactly `t`.
  have hrank := Matrix.le_rank_map_intCast_of_isUnit_submatrix (K := K) A id _ hu
  have hle := (A.map (Int.castRingHom K)).rank_le_card_height
  rw [Fintype.card_fin] at hle
  have hrow : (A.map (Int.castRingHom K)).row = fun (i : Fin t) (j : Fin n) ↦ (x i j : K) := by
    ext i j
    simp [A]
  rw [← hrow, linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    Matrix.finrank_span_range_row, Fintype.card_fin]
  omega

end PackedMatrix

end TauCeti
