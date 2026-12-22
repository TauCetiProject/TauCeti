/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing

/-!
# An explicit isometry between frames with the same Gram matrix

For a Hermitian `J` and frames `X`, `Y = X M` with the same invertible Gram matrix
`G = Xᴴ J X = Yᴴ J Y`, the matrix `Matrix.frameTransport J X Y = 1 + (Y - X) G⁻¹ Xᴴ J` carries `X`
to `Y` (`Matrix.frameTransport_mul`) and is an isometry of `J`
(`Matrix.conjTranspose_frameTransport_mul_mul`). Unlike Witt's theorem
(`Matrix.unitaryGroupOf.exists_mem_mul_eq_of_conjTranspose_mul_mul_eq`), this is a formula in
`X` and `Y`, so it depends continuously on the frames where `Xᴴ J X` is invertible.
-/

public section

namespace Matrix

variable {n m R : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CommRing R]
  [StarRing R] {J : Matrix n n R} {X Y : Matrix n m R}

/-- The matrix `1 + (Y - X) (Xᴴ J X)⁻¹ Xᴴ J`, an isometry of the Hermitian form `J` carrying the
frame `X` to `Y` when they have the same invertible Gram matrix and `Y` lies in the span of `X`. -/
noncomputable def frameTransport (J : Matrix n n R) (X Y : Matrix n m R) : Matrix n n R :=
  1 + (Y - X) * (Xᴴ * J * X)⁻¹ * Xᴴ * J

theorem frameTransport_def (J : Matrix n n R) (X Y : Matrix n m R) :
    frameTransport J X Y = 1 + (Y - X) * (Xᴴ * J * X)⁻¹ * Xᴴ * J := (rfl)

/-- If the Gram matrix `Xᴴ J X` is invertible, `Matrix.frameTransport J X Y` carries `X` to `Y`. -/
theorem frameTransport_mul (hG : IsUnit (Xᴴ * J * X).det) : frameTransport J X Y * X = Y := by
  rw [frameTransport_def, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, nonsing_inv_mul _ hG, Matrix.mul_one, add_sub_cancel]

/-- If `J` is Hermitian, `Y = X M` and `Y` has the same Gram matrix as `X`, then
`Matrix.frameTransport J X Y` is an isometry of `J`. (If the Gram matrix is singular, the
transport is `1`.) -/
theorem conjTranspose_frameTransport_mul_mul (hJ : J.IsHermitian) {M : Matrix m m R}
    (hY : Y = X * M) (hgram : Yᴴ * J * Y = Xᴴ * J * X) :
    (frameTransport J X Y)ᴴ * J * frameTransport J X Y = J := by
  subst hY
  rw [frameTransport_def]
  rcases em' (IsUnit (Xᴴ * J * X).det) with hG | hG
  · simp [nonsing_inv_apply_not_isUnit _ hG]
  set G := Xᴴ * J * X
  set P := G⁻¹ * Xᴴ * J
  -- `Xᴴ J = G P` and `J X = Pᴴ G`.
  have hP : Xᴴ * J = G * P := by
    simp only [P, ← Matrix.mul_assoc, mul_nonsing_inv G hG, Matrix.one_mul]
  have hP' : J * X = Pᴴ * G := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hJ.eq, G, Matrix.mul_assoc] using
      congrArg conjTranspose hP
  have hN : G * (M - 1) + (M - 1)ᴴ * G + (M - 1)ᴴ * G * (M - 1) = 0 := by
    have hMGM : Mᴴ * G * M - G = 0 :=
      sub_eq_zero.2 (Eq.trans (by simp only [G, conjTranspose_mul, Matrix.mul_assoc]) hgram)
    rw [← hMGM, conjTranspose_sub, conjTranspose_one]
    noncomm_ring
  -- The transport is `1 + Q` with `Q = X (M - 1) P`.
  have hg : 1 + (X * M - X) * G⁻¹ * Xᴴ * J = 1 + X * (M - 1) * P := by
    simp only [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [hg]
  set Q := X * (M - 1) * P
  have h1 : J * Q = Pᴴ * (G * (M - 1)) * P := by simp only [Q, ← Matrix.mul_assoc, hP']
  have h2 : Qᴴ * J = Pᴴ * ((M - 1)ᴴ * G) * P := by
    simp only [Q, conjTranspose_mul, Matrix.mul_assoc, hP]
  have h3 : Qᴴ * J * Q = Pᴴ * ((M - 1)ᴴ * G * (M - 1)) * P := by
    simp only [Q, G, conjTranspose_mul, Matrix.mul_assoc]
  calc (1 + Q)ᴴ * J * (1 + Q) = J + (J * Q + Qᴴ * J + Qᴴ * J * Q) := by
        rw [conjTranspose_add, conjTranspose_one]
        noncomm_ring
    _ = J := by
        rw [h3, h1, h2, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add, hN,
          Matrix.mul_zero, Matrix.zero_mul, add_zero]

end Matrix
